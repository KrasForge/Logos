/-!
Praxis: hash-chain conservation (storage/integrity.py, storage/journal.py).

An append-only journal chains each entry's hash from the previous head and tracks a conserved accounting balance
(credits minus debits). Under collision resistance and non-genesis outputs of the link hash `H`, no entry can be
inserted, removed, reordered, or mutated without changing the head hash, and any valid hash-chained ledger of
arbitrary length conserves the net balance equal to the initial balance plus the sum of entry deltas.
-/
namespace HashChain

/-- Collision resistance for a two-argument compression function `H prev payload`. -/
def Injective2 {α β γ : Type} (H : α → β → γ) : Prop :=
  ∀ {a₁ a₂ b₁ b₂}, H a₁ b₁ = H a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂

/-- No compressed link hash collides with the genesis anchor. -/
def NonGenesis {α β : Type} (H : α → β → α) (genesis : α) : Prop :=
  ∀ a b, H a b ≠ genesis

/-- A ledger entry carrying an opaque payload and nonnegative credit/debit amounts. -/
structure Entry (Payload : Type) where
  payload : Payload
  credit : Nat
  debit : Nat
  deriving DecidableEq

/-- Signed accounting delta contributed by a single entry. -/
def Entry.delta {Payload : Type} (e : Entry Payload) : Int :=
  (e.credit : Int) - (e.debit : Int)

/-- Cumulative net delta across a list of entries. -/
def netDelta {Payload : Type} : List (Entry Payload) → Int
  | [] => 0
  | e :: es => e.delta + netDelta es

theorem netDelta_append {Payload : Type} (xs ys : List (Entry Payload)) :
    netDelta (xs ++ ys) = netDelta xs + netDelta ys := by
  induction xs with
  | nil => simp [netDelta]
  | cons e es ih =>
    simp [netDelta, ih, Int.add_assoc]

/-- Fold the compression function left-to-right from `seed` over a list of entries. -/
def chainHead {Hash Payload : Type} (H : Hash → Entry Payload → Hash) (seed : Hash) :
    List (Entry Payload) → Hash
  | [] => seed
  | e :: es => chainHead H (H seed e) es

theorem chainHead_append {Hash Payload : Type} (H : Hash → Entry Payload → Hash) (seed : Hash)
    (xs ys : List (Entry Payload)) :
    chainHead H seed (xs ++ ys) = chainHead H (chainHead H seed xs) ys := by
  induction xs generalizing seed with
  | nil => rfl
  | cons e es ih => exact ih (H seed e)

/-- Helper: folding from the right (snoc view) exposes the final link directly. -/
theorem chainHead_concat {Hash Payload : Type} (H : Hash → Entry Payload → Hash) (seed : Hash)
    (xs : List (Entry Payload)) (e : Entry Payload) :
    chainHead H seed (xs ++ [e]) = H (chainHead H seed xs) e := by
  rw [chainHead_append]
  rfl

/-- Snoc-style induction on lists. -/
private theorem list_snoc_ind {α : Type} {motive : List α → Prop}
    (nil : motive [])
    (snoc : ∀ xs x, motive xs → motive (xs ++ [x]))
    (xs : List α) : motive xs := by
  have h : ∀ ys : List α, motive ys.reverse := by
    intro ys
    induction ys with
    | nil => exact nil
    | cons y ys ih => simpa [List.reverse_cons] using snoc ys.reverse y ih
  simpa [List.reverse_reverse] using h xs.reverse

/-- Every list is either empty or of the form `init ++ [last]`. -/
private theorem list_nil_or_snoc {α : Type} (xs : List α) :
    xs = [] ∨ ∃ init last, xs = init ++ [last] := by
  induction xs using list_snoc_ind with
  | nil => exact Or.inl rfl
  | snoc init last _ => exact Or.inr ⟨init, last, rfl⟩

/-- Under collision resistance, equal-length chains with the same head hash have identical entries. -/
theorem chainHead_injective_eq_len {Hash Payload : Type} {H : Hash → Entry Payload → Hash}
    (inj : Injective2 H) {seed : Hash} {xs ys : List (Entry Payload)}
    (hlen : xs.length = ys.length) (heq : chainHead H seed xs = chainHead H seed ys) :
    xs = ys := by
  induction xs using list_snoc_ind generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => cases hlen
  | snoc xs x ih =>
    rcases list_nil_or_snoc ys with rfl | ⟨ys', y, rfl⟩
    · simp at hlen
    · rw [chainHead_concat, chainHead_concat] at heq
      obtain ⟨hprev, hlast⟩ := inj heq
      simp at hlen
      rw [ih hlen hprev, hlast]

/-- Under collision resistance and non-genesis outputs, the head hash uniquely determines the entire
history of arbitrary length: neither insertion, deletion, reordering, nor mutation preserves the head. -/
theorem chainHead_injective {Hash Payload : Type} {H : Hash → Entry Payload → Hash}
    {genesis : Hash} (inj : Injective2 H) (ng : NonGenesis H genesis)
    {xs ys : List (Entry Payload)} (heq : chainHead H genesis xs = chainHead H genesis ys) :
    xs = ys := by
  induction xs using list_snoc_ind generalizing ys with
  | nil =>
    rcases list_nil_or_snoc ys with rfl | ⟨ys', y, rfl⟩
    · rfl
    · rw [chainHead_concat] at heq
      exact absurd heq.symm (ng _ _)
  | snoc xs x ih =>
    rcases list_nil_or_snoc ys with rfl | ⟨ys', y, rfl⟩
    · rw [chainHead_concat] at heq
      exact absurd heq (ng _ _)
    · rw [chainHead_concat, chainHead_concat] at heq
      obtain ⟨hprev, hlast⟩ := inj heq
      rw [ih hprev, hlast]

/-- Tampering with any entry in a chain strictly changes its head hash. -/
theorem tamper_changes_head {Hash Payload : Type} {H : Hash → Entry Payload → Hash}
    {genesis : Hash} (inj : Injective2 H) (ng : NonGenesis H genesis)
    {xs ys : List (Entry Payload)} (hne : xs ≠ ys) :
    chainHead H genesis xs ≠ chainHead H genesis ys :=
  fun heq => hne (chainHead_injective inj ng heq)

/-- A hash-chained ledger state linking a genesis anchor and initial balance to a final head and balance. -/
inductive ValidLedger {Hash Payload : Type} (H : Hash → Entry Payload → Hash)
    (genesis : Hash) (initial : Int) : List (Entry Payload) → Hash → Int → Prop
  | empty : ValidLedger H genesis initial [] genesis initial
  | append {xs : List (Entry Payload)} {head : Hash} {bal : Int} (e : Entry Payload) :
      ValidLedger H genesis initial xs head bal →
      ValidLedger H genesis initial (xs ++ [e]) (H head e) (bal + e.delta)

/-- Every valid hash-chained ledger's final head matches `chainHead`. -/
theorem validLedger_head {Hash Payload : Type} {H : Hash → Entry Payload → Hash}
    {genesis : Hash} {initial : Int} {xs : List (Entry Payload)} {head : Hash} {bal : Int}
    (v : ValidLedger H genesis initial xs head bal) :
    head = chainHead H genesis xs := by
  induction v with
  | empty => rfl
  | append e _ ih => rw [chainHead_concat, ih]

/-- Unbounded balance conservation: across any valid hash-chained ledger of arbitrary length,
the final balance equals `initial + netDelta xs`. -/
theorem ledger_conserves_balance {Hash Payload : Type} {H : Hash → Entry Payload → Hash}
    {genesis : Hash} {initial : Int} {xs : List (Entry Payload)} {head : Hash} {bal : Int}
    (v : ValidLedger H genesis initial xs head bal) :
    bal = initial + netDelta xs := by
  induction v with
  | empty => simp [netDelta]
  | append e _ ih =>
    rw [ih, netDelta_append]
    simp [netDelta, Int.add_assoc]

/-- Conservation under head-hash commitment: two valid ledgers from the same genesis and initial balance
that commit to the same head hash have identical histories and identical conserved balances. -/
theorem same_head_conserves_history_and_balance {Hash Payload : Type} {H : Hash → Entry Payload → Hash}
    {genesis : Hash} {initial : Int} (inj : Injective2 H) (ng : NonGenesis H genesis)
    {xs ys : List (Entry Payload)} {head : Hash} {bal₁ bal₂ : Int}
    (v₁ : ValidLedger H genesis initial xs head bal₁)
    (v₂ : ValidLedger H genesis initial ys head bal₂) :
    xs = ys ∧ bal₁ = bal₂ := by
  have hhead : chainHead H genesis xs = chainHead H genesis ys :=
    (validLedger_head v₁).symm.trans (validLedger_head v₂)
  have hhist : xs = ys := chainHead_injective inj ng hhead
  have hbal : bal₁ = bal₂ := by
    rw [ledger_conserves_balance v₁, ledger_conserves_balance v₂, hhist]
  exact ⟨hhist, hbal⟩

/-- Non-vacuity witness: a concrete collision-free link function has a valid two-entry chain
whose head changes when an entry is tampered with. -/
theorem nonempty_chain_witness :
    ∃ (e₁ e₂ e₂' : Entry String),
      let H : List (Entry String) → Entry String → List (Entry String) := fun acc e => e :: acc
      ValidLedger H [] 10 [e₁, e₂] (H (H [] e₁) e₂) 13 ∧
      chainHead H [] [e₁, e₂] ≠ chainHead H [] [e₁, e₂'] := by
  let e₁ : Entry String := ⟨"deposit", 5, 0⟩
  let e₂ : Entry String := ⟨"withdraw", 0, 2⟩
  let e₂' : Entry String := ⟨"withdraw", 0, 3⟩
  let H : List (Entry String) → Entry String → List (Entry String) := fun acc e => e :: acc
  refine ⟨e₁, e₂, e₂', ?_, ?_⟩
  · have h1 : ValidLedger H [] 10 ([] ++ [e₁]) (H [] e₁) (10 + e₁.delta) := .append e₁ .empty
    have h2 : ValidLedger H [] 10 (([e₁]) ++ [e₂]) (H (H [] e₁) e₂) ((10 + e₁.delta) + e₂.delta) :=
      .append e₂ h1
    exact h2
  · intro heq
    simp [chainHead, e₁, e₂, e₂'] at heq

end HashChain
