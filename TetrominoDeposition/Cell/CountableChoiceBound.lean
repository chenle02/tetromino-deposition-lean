/-
Le Chen. Tracking from a fixed terminal through successive fresh intervals. Book, Chapter 14.
Physical units.
-/
module

public import TetrominoDeposition.Cell.DeliveryFailure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {n : Counts} {b : Marks} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r : ℝ}

lemma countable_choice_bound {J : Ω → ℤ} {R : Ω → Catalogue}
    (hi : IndepFun J R P) (hm : Measurable J)
    (B : ℤ → Set Catalogue) (hb : ∀ z, MeasurableSet (B z))
    (hc : 0 ≤ c) (hu : ∀ z, P.real (R ⁻¹' B z) ≤ c) :
    P.real {ω | R ω ∈ B (J ω)} ≤ c := by
  let F := fun z : ℤ => J ⁻¹' {z}
  have hd : Pairwise (fun i j => Disjoint (F i) (F j)) := by
    intro i j hij
    exact disjoint_left.mpr fun ω h₁ h₂ =>
      hij ((show J ω = i from h₁).symm.trans (show J ω = j from h₂))
  have hf (i : ℤ) : MeasurableSet (F i) := hm (measurableSet_singleton i)
  have he : {ω | R ω ∈ B (J ω)} ⊆ ⋃ z, F z ∩ (R ⁻¹' B z) :=
    fun ω h => mem_iUnion.mpr ⟨J ω,rfl,h⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hc,ofReal_measureReal (measure_ne_top _ _)]
  refine ((measure_mono he).trans (measure_iUnion_le _)).trans ?_
  have h₁ (z : ℤ) : P (F z ∩ (R ⁻¹' B z)) ≤ P (F z) * ENNReal.ofReal c := by
    rw [show F z = J ⁻¹' {z} from rfl,
      hi.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton z) (hb z)]
    refine mul_le_mul_right ?_ _
    simpa only [ofReal_measureReal (measure_ne_top P _)] using ENNReal.ofReal_le_ofReal (hu z)
  refine (tsum_le_tsum h₁).trans ?_
  rw [ENNReal.tsum_mul_right,← measure_iUnion hd hf]
  exact mul_le_of_le_one_left (by simp) (prob_le_one)

end Chord

end TetrominoDeposition.Cell
