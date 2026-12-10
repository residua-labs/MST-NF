import MSTNF.Layers.Hyper.Semiring
namespace Round2.Weighted
open Round2 Round2.Hypergraph

abbrev FVector (n cap : Nat) := Fin n → Fin (cap+1)
def VecLE (x y : FVector n cap) : Prop := ∀ i, (x i).val ≤ (y i).val

def sumRank : (n : Nat) → FVector n cap → Nat
  | 0,_ => 0
  | n+1,x => (x 0).val + sumRank n (fun i => x i.succ)

theorem sumRank_bound (x : FVector n cap) : sumRank n x ≤ n*cap := by
  induction n with
  | zero => simp [sumRank]
  | succ n ih =>
      have tail := ih (fun i => x i.succ)
      have head := (x 0).isLt
      simp only [sumRank,Nat.succ_mul]
      omega

theorem sumRank_mono {x y : FVector n cap} (h : VecLE x y) : sumRank n x ≤ sumRank n y := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
      have tail := ih (x := fun i => x i.succ) (y := fun i => y i.succ) (fun i => h i.succ)
      have head := h 0
      simp only [sumRank]
      omega

theorem sumRank_equal {x y : FVector n cap} (h : VecLE x y)
    (eq : sumRank n x = sumRank n y) : x = y := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
      have ht : VecLE (fun i => x i.succ) (fun i => y i.succ) := fun i => h i.succ
      have hm := sumRank_mono ht
      have h0 := h 0
      simp only [sumRank] at eq
      have he0 : x 0 = y 0 := Fin.ext (by omega)
      have heT : sumRank n (fun i => x i.succ) = sumRank n (fun i => y i.succ) := by omega
      have hi := ih ht heT
      funext i
      refine Fin.cases he0 (fun j => congrFun hi j) i

theorem chain_rank_stabilizes [DecidableEq A] (seq : Nat → A) (rank : A → Nat)
    (bound : Nat) (bounded : ∀ k, rank (seq k) ≤ bound)
    (progress : ∀ k, seq (k+1) ≠ seq k → rank (seq k) < rank (seq (k+1))) :
    ∃ k, k ≤ bound ∧ seq (k+1) = seq k := by
  have grow : ∀ n, (∃ k, k < n ∧ seq (k+1) = seq k) ∨ rank (seq 0)+n ≤ rank (seq n) := by
    intro n
    induction n with
    | zero => exact Or.inr (by omega)
    | succ n ih =>
        rcases ih with ⟨k,hk,he⟩ | hn
        · exact Or.inl ⟨k,by omega,he⟩
        · by_cases he : seq (n+1) = seq n
          · exact Or.inl ⟨n,by omega,he⟩
          · have hp := progress n he; exact Or.inr (by omega)
  rcases grow (bound+1) with ⟨k,hk,he⟩ | hg
  · exact ⟨k,by omega,he⟩
  · have hb := bounded (bound+1); omega

/-- Uniform finite-height convergence for ANY monotone transformer on n
bounded-count cells. No global inflationarity of F is assumed; monotonicity
makes its iteration from bottom ascending. -/
theorem finite_vector_fixed (F : FVector n cap → FVector n cap)
    (mono : ∀ x y, VecLE x y → VecLE (F x) (F y)) :
    F (iterate F (fun _ => 0) (n*cap)) = iterate F (fun _ => 0) (n*cap) := by
  letI : DecidableEq (FVector n cap) := fun x y =>
    decidable_of_iff (∀ i, x i = y i) ⟨funext,congrFun⟩
  have asc : ∀ k, VecLE (iterate F (fun _ => 0) k) (iterate F (fun _ => 0) (k+1)) := by
    intro k
    induction k with
    | zero => intro i; exact Nat.zero_le _
    | succ k ih => exact mono _ _ ih
  have prog : ∀ k, iterate F (fun _ => 0) (k+1) ≠ iterate F (fun _ => 0) k →
      sumRank n (iterate F (fun _ => 0) k) < sumRank n (iterate F (fun _ => 0) (k+1)) := by
    intro k hn
    have hm := sumRank_mono (asc k)
    have ne : sumRank n (iterate F (fun _ => 0) k) ≠ sumRank n (iterate F (fun _ => 0) (k+1)) :=
      fun he => hn (sumRank_equal (asc k) he).symm
    omega
  obtain ⟨k,hk,he⟩ := chain_rank_stabilizes (iterate F (fun _ => 0)) (sumRank n)
    (n*cap) (fun k => sumRank_bound _) prog
  rw [stable_after F (fun _ => 0) k (n*cap) he hk]
  exact he

/-- Arbitrary finite ground hypergraphs over saturating count-at-two converge
by 2*n rounds, even with cycles and multi-premise hyperedges. -/
theorem bounded_count_all_graphs (E : List (Edge n × Count2)) (b : Fin n → Count2) :
    wStep count2 E b (wNaive count2 E b (n*2)) = wNaive count2 E b (n*2) :=
  finite_vector_fixed (cap := 2) (wStep count2 E b) (fun x y h => wStep_mono count2 E b x y h)

theorem bounded_count_least (E : List (Edge n × Count2)) (b : Fin n → Count2) :
    ∀ t, VLe count2 (wStep count2 E b t) t → VLe count2 (wNaive count2 E b (n*2)) t :=
  (weighted_least_fixed_point count2 E b (n*2) (bounded_count_all_graphs E b)).2

end Round2.Weighted
