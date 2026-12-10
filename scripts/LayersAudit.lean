import MSTNF.Layers
import Lean

open Lean Elab Command

-- Check all theorems in the standalone layer development, including private
-- proof helpers, with the same axiom collector as the repository audit.
#eval show CommandElabM Unit from do
  let env ← getEnv
  let modules := env.header.moduleNames.filter (fun name => Name.isPrefixOf `MSTNF.Layers name)
  let mut theorems := 0
  for (name, info) in env.constants.map₁.toList do
    let some index := env.getModuleIdxFor? name | continue
    let moduleName := env.header.moduleNames[index.toNat]!
    unless modules.contains moduleName do continue
    match info with
    | .axiomInfo _ =>
      -- Lean 4.14 also uses axiom info for synthetic runtime declarations.
      -- Reject source declarations here and check every theorem's dependencies below.
      if (← findDeclarationRangesCore? name).isSome then
        throwError m!"Unexpected source axiom {name} in {moduleName}"
    | .thmInfo _ =>
      theorems := theorems + 1
      let (_, state) := ((CollectAxioms.collect name).run env).run {}
      for axiomName in state.axioms.toList do
        unless axiomName == `propext || axiomName == `Quot.sound do
          throwError m!"Unexpected axiom {axiomName} in {name} ({moduleName})"
    | _ => pure ()
  unless modules.size > 1 && theorems > 0 do
    throwError "The layer audit must cover the imported theory"
  logInfo m!"LAYER_AXIOM_AUDIT_OK modules={modules.size} theorems={theorems}"
