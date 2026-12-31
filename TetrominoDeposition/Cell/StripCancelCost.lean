/-
Le Chen. Exterior cancellation and the cost of one strip visit. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripCancelPoint

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G J L D : Ω → ℝ} {E : Set Ω} {B : ℝ}

omit [MeasurableSpace Ω] in
lemma strip_cost_point {x : Ω} (hB : 0 ≤ B) (hd : |D x| ≤ 4*B)
    (hp : 0 < G x - J x → x ∈ E)
    (hu : max (G x - J x - 2*B) 0 ≤ L x)
    (hl : max (J x - G x) 0 ≤ L x) :
    |(G x - J x) * D x| ≤
      2*B * E.indicator (fun y => |D y|) x + 4*B * L x := by
  have ht := (le_max_left _ _).trans hu
  have hb := (le_max_left _ _).trans hl
  have hn := (le_max_right _ _).trans hl
  have hc := mul_le_mul_of_nonneg_left hd hn
  rw [abs_mul,mul_comm (4*B)]
  by_cases hx : x ∈ E
  · rw [indicator_of_mem hx]
    refine le_trans ?_ (add_le_add le_rfl hc)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr
      ⟨by linarith,by linarith⟩) (abs_nonneg _)
  rw [indicator_of_notMem hx,mul_zero,zero_add]
  have h := le_of_not_gt (mt hp hx)
  exact (mul_le_mul_of_nonneg_right (abs_le.mpr
    ⟨by linarith, h.trans hn⟩) (abs_nonneg _)).trans hc

end Chord

end TetrominoDeposition.Cell
