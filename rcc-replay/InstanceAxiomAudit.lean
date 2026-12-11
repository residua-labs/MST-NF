import InstanceConformanceControl
import Lean

open Lean Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let modules := [`MSTNF.Layers.Instances.Algebra, `MSTNF.Layers.Instances.Interpretation,
    `MSTNF.Layers.Instances.Cutoff, `InstanceIntentClosure, `InstanceConformanceControl]
  for moduleName in modules do
    let mut theorems := 0
    for (name, info) in env.constants.map₁.toList do
      let some index := env.getModuleIdxFor? name | continue
      unless env.header.moduleNames[index.toNat]! == moduleName do continue
      match info with
      | .axiomInfo _ =>
        -- Lean also represents some generated declarations as axioms.
        if (← findDeclarationRangesCore? name).isSome then
          throwError m!"Unexpected source axiom {name} in {moduleName}"
      | .thmInfo _ =>
        theorems := theorems + 1
        let (_, state) := ((CollectAxioms.collect name).run env).run {}
        for axiomName in state.axioms.toList do
          unless axiomName == `propext || axiomName == `Quot.sound do
            throwError m!"Unexpected axiom {axiomName} in {name} ({moduleName})"
      | _ => pure ()
    unless theorems > 0 do
      throwError m!"No theorems audited in {moduleName}"
    logInfo m!"INSTANCE_AXIOM_MODULE_OK module={moduleName} theorems={theorems}"
  logInfo m!"INSTANCE_AXIOM_AUDIT_OK modules={modules.length} allowed=propext,Quot.sound"
