import Lean
/-! Lists the theorems of the given modules and every axiom that any of their constants rests on.
    It reads the compiled files and runs none of their code, so they cannot talk back. -/
open Lean

partial def visit (env : Environment) (todo : List Name) (seen : NameSet) (found : Array Name) : NameSet × Array Name :=
  match todo with
  | [] => (seen, found)
  | name :: rest =>
    if seen.contains name then visit env rest seen found else
    let seen := seen.insert name
    match env.find? name with
    | none => visit env rest seen (found.push name)
    | some info =>
      let found := if info matches .axiomInfo _ then found.push name else found
      let used := info.type.getUsedConstants ++ ((info.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
      let more := match info with
        | .inductInfo i => i.ctors ++ i.all
        | .ctorInfo c => [c.induct]
        | .recInfo r => r.all
        | _ => []
      visit env (used.toList ++ more ++ rest) seen found

def main (modules : List String) : IO UInt32 := do
  initSearchPath (← findSysroot) [← IO.currentDir]
  let names := modules.map String.toName
  let env ← importModules (names.map fun n => { module := n }).toArray {}
  let ours := names.filterMap env.getModuleIdx?
  let mut theorems := #[]
  let mut suspects := #[]
  for home in ours do
   let data := env.header.moduleData[home.toNat]!
   for name in data.constNames, info in data.constants do
    let (_, axioms) := visit env [name] {} #[]
    unless axioms.isEmpty do suspects := suspects.push (name, axioms)
    if (info matches ConstantInfo.thmInfo _) && !name.isInternalDetail then theorems := theorems.push name
  let text (n : Name) := Json.str (n.toString (escape := false))
  let rests := suspects.map fun (n, axioms) => Json.mkObj [("name", text n), ("axioms", .arr (axioms.map text))]
  IO.println (Json.mkObj [("theorems", .arr (theorems.map text)), ("rests", .arr rests)]).compress
  return 0
