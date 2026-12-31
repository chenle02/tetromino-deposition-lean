/-
Le Chen. Uniform anchor cylinders from equal next-site probabilities. Book, Chapters 1 and 17.
-/
module

public import TetrominoDeposition.Ring.Cylinders
public import Mathlib.Data.Finset.Max
public import Mathlib.MeasureTheory.Measure.Continuity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {L : ℕ} [NeZero L] {K : Ω → Time → ℕ} {X : Ω → ℕ → ZMod L}

/-- On monotone paths the event of seeing rank j by the horizon increases
to the whole space, up to a null set. -/
lemma rank_exhaustion (hub : ∀ᵐ ω ∂P, ∀ j : ℕ, ∃ t : ℕ, j < K ω t)
    (hmono : ∀ᵐ ω ∂P, Monotone (K ω)) (j : ℕ) (E : Set Ω) :
    P E = ⨆ n : ℕ, P {ω | ω ∈ E ∧ j < K ω n} := by
  let A (n : ℕ) := {ω | ω ∈ E ∧ Monotone (K ω) ∧ j < K ω n}
  have hm : Monotone A := by
    intro n m hnm ω hw
    exact ⟨hw.1,hw.2.1,hw.2.2.trans_le (hw.2.1 (Nat.cast_le.mpr hnm))⟩
  have he : E =ᵐ[P] ⋃ n, A n := by
    filter_upwards [hub,hmono] with ω hu hw
    obtain ⟨n,hn⟩ := hu j
    exact ⟨fun h => mem_iUnion.mpr ⟨n,h,hw,hn⟩,
      fun h => (mem_iUnion.mp h).choose_spec.1⟩
  rw [measure_congr he,hm.measure_iUnion]
  refine iSup_congr fun n => measure_congr ?_
  filter_upwards [hmono] with ω hw
  simp [A, hw]

/-- Disjoint equal-mass slices exhaust E. Only the cardinality of the
ring is inverted, including when E has measure zero. -/
lemma uniform_slice {E : Set Ω} (mE : MeasurableSet E) {f : Ω → ZMod L} (mf : Measurable f)
    (he : ∀ i i', P (E ∩ f ⁻¹' {i}) = P (E ∩ f ⁻¹' {i'})) (i : ZMod L) :
    P (E ∩ f ⁻¹' {i}) = P E * uniformOn (univ : Set (ZMod L)) {i} := by
  let A (x : ZMod L) := E ∩ f ⁻¹' {x}
  have ma (x) : MeasurableSet (A x) := mE.inter (mf (measurableSet_singleton x))
  have hd : Pairwise (Disjoint on A) := by
    intro x y hxy
    exact Set.disjoint_left.mpr fun ω hx hy =>
      hxy ((show f ω = x from hx.2).symm.trans hy.2)
  have hu : ⋃ x, A x = E := by
    ext ω
    exact ⟨fun h => (mem_iUnion.mp h).choose_spec.1,
      fun h => mem_iUnion.mpr ⟨f ω,h,rfl⟩⟩
  have hs : P E = P (A i) * L := by
    calc
      P E = P (⋃ x, A x) := congrArg P hu.symm
      _ = ∑ x, P (A x) := by rw [measure_iUnion hd ma,tsum_fintype]
      _ = ∑ _x : ZMod L, P (A i) := Finset.sum_congr rfl fun x _ => he x i
      _ = P (A i) * L := by
        rw [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,mul_comm]
  have hL : (L : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  rw [hs,uniformOn_univ,Measure.count_singleton,ZMod.card,div_eq_mul_inv,one_mul,
    ENNReal.mul_inv_cancel_right hL (ENNReal.natCast_ne_top L)]

/-- Test an arbitrary finite set of ranks. At each step leave all
unobserved earlier ranks free and remove the largest specified rank. -/
theorem cylinders_of_symmetry (mK : Measurable K) (mX : Measurable X)
    (hub : ∀ᵐ ω ∂P, ∀ j : ℕ, ∃ t : ℕ, j < K ω t)
    (hmono : ∀ᵐ ω ∂P, Monotone (K ω))
    (h : ∀ (j : ℕ) (s : Finset ℕ), (∀ k ∈ s, k < j) →
      ∀ (v : ℕ → ZMod L) (D : Set (Time → ℕ)), MeasurableSet D →
      ∀ (T : Time) (i i' : ZMod L),
        P {ω | K ω ∈ D ∧ (∀ k ∈ s, X ω k = v k) ∧ j < K ω T ∧ X ω j = i} =
        P {ω | K ω ∈ D ∧ (∀ k ∈ s, X ω k = v k) ∧ j < K ω T ∧ X ω j = i'}) :
    ∀ (s : Finset ℕ) (v : ℕ → ZMod L) (D : Set (Time → ℕ)), MeasurableSet D →
      P {ω | K ω ∈ D ∧ ∀ k ∈ s, X ω k = v k} =
        P (K ⁻¹' D) * ∏ k ∈ s, (uniformOn (univ : Set (ZMod L))) {v k} := by
  intro s v D hD
  induction s using Finset.induction_on_max with
  | empty => simp [Set.preimage]
  | insert j s hs ih =>
    have hj : j ∉ s := fun hj => (hs j hj).false
    let E := {ω | K ω ∈ D ∧ ∀ k ∈ s, X ω k = v k}
    let f (ω : Ω) := X ω j
    have mx (k : ℕ) : Measurable (fun ω => X ω k) := mX.eval
    have mc : MeasurableSet {ω | ∀ k ∈ s, X ω k = v k} := by
      refine test_forall fun k : ℕ => ?_
      exact test_imp (test_const (k ∈ s)) (mx k (measurableSet_singleton (v k)))
    have mE : MeasurableSet E := (mK hD).inter mc
    have he (i i' : ZMod L) : P (E ∩ f ⁻¹' {i}) = P (E ∩ f ⁻¹' {i'}) := by
      rw [rank_exhaustion hub hmono j (E ∩ f ⁻¹' {i}),
        rank_exhaustion hub hmono j (E ∩ f ⁻¹' {i'})]
      refine iSup_congr fun n => ?_
      have eq (x : ZMod L) : {ω | ω ∈ E ∩ f ⁻¹' {x} ∧ j < K ω n} =
          {ω | K ω ∈ D ∧ (∀ k ∈ s, X ω k = v k) ∧ j < K ω n ∧ X ω j = x} := by
        ext ω
        change (((K ω ∈ D ∧ ∀ k ∈ s, X ω k = v k) ∧ X ω j = x) ∧ j < K ω n) ↔
          K ω ∈ D ∧ (∀ k ∈ s, X ω k = v k) ∧ j < K ω n ∧ X ω j = x
        exact ⟨fun ⟨⟨⟨a,b⟩,c⟩,d⟩ => ⟨a,b,d,c⟩,fun ⟨a,b,d,c⟩ => ⟨⟨⟨a,b⟩,c⟩,d⟩⟩
      rw [eq,eq]
      exact h j s hs v D hD n i i'
    have eq : {ω | K ω ∈ D ∧ ∀ k ∈ insert j s, X ω k = v k} = E ∩ f ⁻¹' {v j} := by
      ext ω
      change (K ω ∈ D ∧ ∀ k ∈ insert j s, X ω k = v k) ↔
        (K ω ∈ D ∧ ∀ k ∈ s, X ω k = v k) ∧ X ω j = v j
      rw [Finset.forall_mem_insert]
      exact ⟨fun ⟨a,b,c⟩ => ⟨⟨a,c⟩,b⟩, fun ⟨⟨a,c⟩,b⟩ => ⟨a,b,c⟩⟩
    rw [eq,uniform_slice mE (mx j) he,Finset.prod_insert hj]
    unfold E
    rw [ih,mul_assoc,mul_comm _ ((uniformOn (univ : Set (ZMod L))) {v j})]

end TetrominoDeposition.Ring
