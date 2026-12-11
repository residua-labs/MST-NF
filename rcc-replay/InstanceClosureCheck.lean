import InstanceConformanceControl
import LayerIntentClosure

open MSTNF.InstanceIntentClosure

example : mandatoryGoals.Nodup := by decide
example : mandatoryGoals.length = 7 := rfl
example : ∀ clause : Clause, clause.statement := (closure_iff_theory.mp ⟨packet⟩)
example : (MSTNF.LayerIntentClosure.mandatoryGoals .one).length = 5 := rfl
example : (MSTNF.LayerIntentClosure.mandatoryGoals .two).length = 13 := rfl

#print axioms closure_iff_theory
#print axioms generic_instance_theory_closed
#print axioms mandatory_certificate_cannot_be_withheld
#print axioms withheld_certificate_refused

#eval IO.println "RCC_INSTANCE_THEORY_OK layer3=7 controls=passed lower_layers=5+13"
