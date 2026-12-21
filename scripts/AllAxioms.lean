import DPLean
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut bad : Array (Name × Name) := #[]
  let mut n : Nat := 0
  for (name, ci) in env.constants.toList do
    match env.getModuleIdxFor? name with
    | some idx =>
      let modName := env.header.moduleNames[idx.toNat]!
      if modName.getRoot == `DPLean then
        if let .thmInfo _ := ci then
          n := n + 1
          let axs ← liftCoreM (collectAxioms name)
          for a in axs do
            if a != ``propext && a != ``Classical.choice && a != ``Quot.sound then
              bad := bad.push (name, a)
    | none => pure ()
  logInfo m!"checked {n} theorems in DPLean; uses of other axioms: {bad.size} {bad}"
