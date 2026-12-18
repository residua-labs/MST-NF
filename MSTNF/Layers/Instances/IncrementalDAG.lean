import MSTNF.Layers.Composition.IncrementalDAG

/-! A producer supplies its cache and ordered trace for the same incremental
request interpreted by the layer. The binding attaches both observations to
that request so consumers can use the layer laws. -/

namespace MSTNF.Instances.IncrementalDAG

open Residua.Incr

structure Binding (q : α → Q) (graph : Graph α n) (snapshot : Cache graph)
    (inputs : Vec Q n) (observers : Vec Bool n)
    (cache : Cache graph) (trace : List (Fin n)) : Prop where
  cache_eq : cache = (stabilize q graph snapshot inputs observers).cache
  trace_eq : trace = recomputationTrace (stabilize q graph snapshot inputs observers).recomputed

variable {α : Type} {n : Nat} {q : α → Q} {graph : Graph α n} {snapshot : Cache graph}
  {inputs : Vec Q n} {observers : Vec Bool n} {cache : Cache graph} {trace : List (Fin n)}

theorem Binding.parity (binding : Binding q graph snapshot inputs observers cache trace)
    (i : Fin n) (needed : necessity graph observers i = true) :
    values graph cache i = full q graph inputs i := by
  rw [binding.cache_eq]
  exact Residua.Incr.parity q graph snapshot inputs observers i needed

theorem Binding.mem_trace_iff (binding : Binding q graph snapshot inputs observers cache trace)
    (i : Fin n) :
    i ∈ trace ↔ (stabilize q graph snapshot inputs observers).recomputed i = true := by
  rw [binding.trace_eq]
  exact mem_recomputationTrace _ i

theorem Binding.cone (binding : Binding q graph snapshot inputs observers cache trace)
    (i : Fin n) (ran : i ∈ trace) :
    changedCone q graph snapshot inputs i = true ∧ necessity graph observers i = true :=
  Residua.Incr.cone q graph snapshot inputs observers i ((binding.mem_trace_iff i).mp ran)

theorem Binding.trace_ordered (binding : Binding q graph snapshot inputs observers cache trace) :
    trace.Pairwise (fun i j => j.val < i.val) := by
  rw [binding.trace_eq]
  exact Residua.Incr.trace_ordered q graph snapshot inputs observers

end MSTNF.Instances.IncrementalDAG
