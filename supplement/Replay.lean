import Lean.Replay
import Lean.Util.CollectAxioms

open Lean

/-- Replay compiled constants over the external imports. Check the axiom
    closure of the theorem bodies in the replayed environment. -/
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let localNames := args.map Name.mkSimple
  let mut deps : Array Import := #[]
  let mut pool : Std.HashMap Name ConstantInfo := {}
  let mut erased := 0
  let mut proofs : Array Name := #[]
  for md in localNames do
    let (data, _) ← readModuleData (← findOLean md)
    let mut count := 0
    for i in data.imports do
      if !localNames.contains i.module then deps := deps.push i
    for c in data.constants do
      match c with
      | .axiomInfo _ =>
        unless c.isUnsafe do throw <| IO.userError s!"local axiom {c.name}"
        erased := erased + 1
      | .thmInfo _ =>
        if c.isUnsafe || c.isPartial || pool.contains c.name then
          throw <| IO.userError s!"bad proof {c.name}"
        proofs := proofs.push c.name
        count := count + 1
      | _ => pure ()
      pool := pool.insert c.name c
    if count == 0 then throw <| IO.userError s!"no proofs found in {md}"
    IO.println s!"{md} {count}"
  let base ← importModules deps {}
  for md in localNames do
    if (base.getModuleIdx? md).isSome then
      throw <| IO.userError s!"replay base already imports {md}"
  for n in proofs do
    if base.contains n then throw <| IO.userError s!"preexisting proof {n}"
  let target ← Environment.replay pool base
  let mut seen : CollectAxioms.State := {}
  for n in proofs do
    let some (.thmInfo _) := target.find? n | throw <| IO.userError s!"lost {n}"
    let (_, state) := ((CollectAxioms.collect n).run target).run seen
    seen := state
  for a in seen.axioms do
    if !["propext", "Classical.choice", "Quot.sound"].contains a.toString then
      throw <| IO.userError s!"unexpected axiom {a}"
  IO.println s!"Unsafe compiler placeholders outside the proofs {erased}"
  IO.println s!"Replayed {proofs.size} theorem declarations from {args.length} local modules."
  IO.println s!"Transitive axioms used by their proofs {seen.axioms.toList}"
