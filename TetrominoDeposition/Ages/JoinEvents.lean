/-
Le Chen. Test an earlier score at a site selected by the later interval. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ClockInput

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}

/-- The first interval is evaluated at the winner of the second one.
Only independence for each fixed site is needed. -/
lemma picked_intersection {P : Measure Ω} {S : ℤ → Ω → ℝ} {Z : Ω → ℝ × ℤ}
    (hZ : AEMeasurable Z P) (hS : ∀ i, AEMeasurable (S i) P)
    (hi : ∀ i, IndepFun (S i) Z P) (s t : ℝ)
    (he : ∀ i, P {ω | s < S i ω} = P {ω | s < S 0 ω}) :
    P.real {ω | s < S (Z ω).2 ω ∧ t < (Z ω).1} =
      P.real {ω | s < S 0 ω} * P.real {ω | t < (Z ω).1} := by
  let A (i : ℤ) := (S i) ⁻¹' Ioi s
  let B (i : ℤ) := {z : ℝ × ℤ | t < z.1 ∧ z.2 = i}
  let L (i : ℤ) := Z ⁻¹' B i
  have hm (i : ℤ) : MeasurableSet (B i) :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurable_snd (measurableSet_singleton i))
  have hd : Pairwise (Disjoint on L) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun ω h₁ h₂ => hij (h₁.2.symm.trans h₂.2)
  have h₁ : {ω | s < S (Z ω).2 ω ∧ t < (Z ω).1} = ⋃ i, A i ∩ L i := by
    ext ω
    simp [A,L,B]
  have h₂ : {ω | t < (Z ω).1} = ⋃ i, L i := by
    ext ω
    simp [L,B]
  have h₃ : Pairwise (Disjoint on (fun i => A i ∩ L i)) :=
    fun i j hij => (hd hij).mono inter_subset_right inter_subset_right
  have h₄ (i : ℤ) : P (A i ∩ L i) = P (A 0) * P (L i) := by
    rw [show P (A 0) = P (A i) from (he i).symm]
    exact (hi i).measure_inter_preimage_eq_mul _ _ measurableSet_Ioi (hm i)
  have hn (i : ℤ) : NullMeasurableSet (L i) P := hZ.nullMeasurableSet_preimage (hm i)
  unfold Measure.real
  rw [h₁,h₂,measure_iUnion₀ (fun i j h => (h₃ h).aedisjoint)
    (fun i => ((hS i).nullMeasurableSet_preimage measurableSet_Ioi).inter (hn i)),
    measure_iUnion₀ (fun i j h => (hd h).aedisjoint) hn]
  simp_rw [h₄]
  rw [ENNReal.tsum_mul_left, ENNReal.toReal_mul]
  rfl

end Diagram

end TetrominoDeposition.Ages
