/-
Le Chen. First tails and fixed scale estimates on the line. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.FixedTailsInterval
public import TetrominoDeposition.Cell.FixedTailsTilt

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical Endgame

namespace FixedTails

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
  {t s : Time} {v h K z c C : ℝ}

lemma flat_le {B L u : ℝ} {y : ℤ} (hb : 0 < B) (hL : 0 < L)
    (hk : K ≤ L*B) (hu : 1 ≤ u/L) :
    flatRisk P N M v s y (u*B) (u*B^2) ≤
      flatRisk P N M v s y (u/L*K) (u/L*K/(1/B)) := by
  have hscale : u/L*K ≤ u*B :=
    (mul_le_mul_of_nonneg_left hk (zero_le_one.trans hu)).trans_eq (by field_simp)
  refine risk_mono hscale ?_
  rw [one_div,div_inv_eq_mul,pow_two,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hscale hb.le

lemma point_tail (hm : MarkedClocks α P N M) (a b : ℝ) :
    P.real {ω | a < |scoreFromZero N (marks ∘ M) .output 0 0 s ω - (s:ℝ)*v|} ≤
      flatRisk P N M v s 0 a b := by
  unfold flatRisk
  refine le_trans (real_event_le ?_) (le_add_of_nonneg_right measureReal_nonneg)
  filter_upwards [search_event hm.1] with ω hw hω
  have he : height (N ω) (M ω) s 0 0 = scoreFromZero N (marks ∘ M) .output 0 0 s ω :=
    (flat_window hw.1 (marks (M ω)) (initialWindow s) 0).symm
  rw [he]
  exact hω

end FixedTails

end TetrominoDeposition.Cell
