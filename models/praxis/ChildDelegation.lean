/-!
Praxis: authority only shrinks on its way down (kernel/capabilities.py, kernel/authority.py).

A capability is a resource with a set of actions, a scope and two limits. `Capability.is_subset_of` compares two of
them, and `delegate` gives a child nothing that is not a subset of something its parent holds. Shown here: that order
is a partial one with meets, and the grants of a child are below those of every ancestor, however deep it sits.
-/
namespace Praxis

/-- A scope is the path of a subtree; the empty one is everything. `scope_contains`: the outer is a prefix.
An MCP grant `server/*` is the subtree `[server]`, and `server/tool` is a leaf in it. The code compares a leaf for
equality, which is a prefix too, so it grants no more than this. -/
abbrev Scope := List String

structure Capability where
  resource : String
  allows : String → Prop
  scope : Scope
  maxBytes : Nat
  expiresAt : Nat

/-- `Capability.is_subset_of`, condition by condition. -/
def Capability.le (a b : Capability) : Prop :=
  a.resource = b.resource ∧ (∀ x, a.allows x → b.allows x) ∧ b.scope <+: a.scope ∧
    a.maxBytes ≤ b.maxBytes ∧ a.expiresAt ≤ b.expiresAt

instance : LE Capability := ⟨Capability.le⟩

theorem le_refl (a : Capability) : a ≤ a :=
  ⟨rfl, fun _ h => h, List.prefix_refl _, Nat.le_refl _, Nat.le_refl _⟩

theorem le_trans {a b c : Capability} (h : a ≤ b) (k : b ≤ c) : a ≤ c :=
  ⟨h.1.trans k.1, fun x hx => k.2.1 x (h.2.1 x hx), k.2.2.1.trans h.2.2.1,
    Nat.le_trans h.2.2.2.1 k.2.2.2.1, Nat.le_trans h.2.2.2.2 k.2.2.2.2⟩

theorem le_antisymm {a b : Capability} (h : a ≤ b) (k : b ≤ a) : a = b := by
  obtain ⟨r, act, s, m, e⟩ := a
  obtain ⟨r', act', s', m', e'⟩ := b
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨_, k2, k3, k4, k5⟩ := k
  have actions : act = act' := funext fun x => propext ⟨h2 x, k2 x⟩
  have scopes : s = s' := k3.eq_of_length (Nat.le_antisymm k3.length_le h3.length_le)
  have bytes : m = m' := Nat.le_antisymm h4 k4
  have expiry : e = e' := Nat.le_antisymm h5 k5
  cases h1; cases actions; cases scopes; cases bytes; cases expiry; rfl

/-- What two capabilities have in common, or nothing when they speak of different things. -/
def meet (a b : Capability) : Option Capability :=
  if a.resource = b.resource then
    let common (scope : Scope) : Capability :=
      ⟨a.resource, fun x => a.allows x ∧ b.allows x, scope, min a.maxBytes b.maxBytes, min a.expiresAt b.expiresAt⟩
    if a.scope <+: b.scope then some (common b.scope)
    else if b.scope <+: a.scope then some (common a.scope)
    else none
  else none

theorem meet_le_left {a b m : Capability} (h : meet a b = some m) : m ≤ a := by
  unfold meet at h
  split at h <;> try contradiction
  split at h
  · cases h; exact ⟨rfl, fun _ h => h.1, ‹_›, Nat.min_le_left _ _, Nat.min_le_left _ _⟩
  · split at h <;> try contradiction
    cases h; exact ⟨rfl, fun _ h => h.1, List.prefix_refl _, Nat.min_le_left _ _, Nat.min_le_left _ _⟩

theorem meet_le_right {a b m : Capability} (h : meet a b = some m) : m ≤ b := by
  unfold meet at h
  split at h <;> try contradiction
  split at h
  · cases h; exact ⟨‹_›, fun _ h => h.2, List.prefix_refl _, Nat.min_le_right _ _, Nat.min_le_right _ _⟩
  · split at h <;> try contradiction
    cases h; exact ⟨‹_›, fun _ h => h.2, ‹_›, Nat.min_le_right _ _, Nat.min_le_right _ _⟩

/-- The meet is the greatest: whatever is below both is below it, and then there is one. -/
theorem le_meet {a b c : Capability} (ha : c ≤ a) (hb : c ≤ b) : ∃ m, meet a b = some m ∧ c ≤ m := by
  obtain ⟨ra, aa, sa, ma, ea⟩ := ha
  obtain ⟨rb, ab, sb, mb, eb⟩ := hb
  unfold meet
  rw [if_pos (ra.symm.trans rb)]
  by_cases inner : a.scope <+: b.scope
  · rw [if_pos inner]
    exact ⟨_, rfl, ra, fun x h => ⟨aa x h, ab x h⟩, sb, Nat.le_min.2 ⟨ma, mb⟩, Nat.le_min.2 ⟨ea, eb⟩⟩
  · have outer : b.scope <+: a.scope :=
      (List.prefix_or_prefix_of_prefix sa sb).resolve_left inner
    rw [if_neg inner, if_pos outer]
    exact ⟨_, rfl, ra, fun x h => ⟨aa x h, ab x h⟩, sa, Nat.le_min.2 ⟨ma, mb⟩, Nat.le_min.2 ⟨ea, eb⟩⟩

/-- What an agent holds. Every grant of the one is covered by some grant of the other. -/
abbrev Grants := List Capability

def Covered (child parent : Grants) : Prop := ∀ c ∈ child, ∃ p ∈ parent, c ≤ p

theorem covered_refl (g : Grants) : Covered g g := fun c h => ⟨c, h, le_refl c⟩

theorem covered_trans {a b c : Grants} (h : Covered a b) (k : Covered b c) : Covered a c := fun x hx =>
  let ⟨y, hy, xy⟩ := h x hx
  let ⟨z, hz, yz⟩ := k y hy
  ⟨z, hz, le_trans xy yz⟩

/-- `AuthorityService.delegate`: refused unless every requested grant is a subset of one the parent holds. -/
inductive Delegated : Grants → Grants → Prop
  | self (g : Grants) : Delegated g g
  | child {root parent : Grants} (requested : Grants) :
      Delegated root parent → Covered requested parent → Delegated root requested

/-- ChildDelegation is monotone: nobody down the chain holds what the root does not. -/
theorem delegation_never_widens {root agent : Grants} (h : Delegated root agent) : Covered agent root := by
  induction h with
  | self => exact covered_refl _
  | child _ _ covered ih => exact covered_trans covered ih

def Permits (g : Grants) (resource action : String) (target : Scope) (bytes now : Nat) : Prop :=
  ∃ c ∈ g, c.resource = resource ∧ c.allows action ∧ c.scope <+: target ∧ bytes ≤ c.maxBytes ∧ now < c.expiresAt

/-- So every request that a descendant may make, the root may make too. -/
theorem descendant_permits_only_what_root_permits {root agent : Grants} (h : Delegated root agent)
    {r a : String} {t : Scope} {n now : Nat} (p : Permits agent r a t n now) : Permits root r a t n now :=
  let ⟨c, hc, cr, ca, cs, cn, ce⟩ := p
  let ⟨d, hd, dr, da, ds, dn, de⟩ := delegation_never_widens h c hc
  ⟨d, hd, dr.symm.trans cr, da a ca, ds.trans cs, Nat.le_trans cn dn, Nat.lt_of_lt_of_le ce de⟩

/-- Nothing here is empty talk: a real narrowing exists, and it is strict. -/
theorem narrowing_exists : ∃ parent child : Grants, Delegated parent child ∧ ¬ Covered parent child := by
  let p : Capability := ⟨"fs", fun _ => True, [], 10, 10⟩
  let c : Capability := ⟨"fs", fun x => x = "read", ["src"], 5, 5⟩
  refine ⟨[p], [c], .child _ (.self _) ?_, ?_⟩
  · intro x hx
    cases List.mem_singleton.1 hx
    exact ⟨p, List.mem_singleton.2 rfl, rfl, fun _ _ => trivial, List.nil_prefix, by decide, by decide⟩
  · intro h
    obtain ⟨x, hx, below⟩ := h p (List.mem_singleton.2 rfl)
    cases List.mem_singleton.1 hx
    exact absurd below.2.2.2.1 (by decide)

end Praxis
