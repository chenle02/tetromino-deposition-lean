/-
Le Chen. Truncating a one-sided flat score at one eighth of the record scale. Book, Chapter
14.
-/
module

public import TetrominoDeposition.Ages.CutMedianMoment
public import TetrominoDeposition.Ages.GapRow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {C B : ℝ}

lemma gap_part {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hC : 0 < C) (hB : 0 < B) (hf : Integrable f μ)
    (hi : Integrable (fun x => f x ^ 2) μ) (hu : (∫ x, f x ^ 2 ∂μ) ≤ (C*B)^2)
    (hp : μ.real {x | (1/8)*B < f x} ≤ 4*(1/(112*C))^2) :
    (∫ x, max (f x) 0 ∂μ) ≤ 3/16*B := by
  have hr : 0 ≤ (1/8)*B := by positivity
  have he : μ.real {x | (1/8)*B < max (f x) 0} ≤ 4*(1/(112*C))^2 := by
    refine le_trans (measureReal_mono ?_) hp
    intro x hx
    exact (lt_max_iff.mp hx).resolve_right (not_lt.mpr hr)
  have hb (x : Ω) : max (f x) 0 ^ 2 ≤ f x ^ 2 := by
    rcases max_choice (f x) 0 with h|h
    · rw [h]
    rw [h,zero_pow two_ne_zero]
    exact sq_nonneg _
  have h := cut_median_moment (f:=fun x => max (f x) 0) hf.pos_part hi hb
    (hu.trans (le_mul_of_one_le_left (sq_nonneg _) (by norm_num : (1:ℝ) ≤ 10)))
    (mul_pos hC hB) (by positivity) hr he
  exact h.trans_eq (by field_simp; ring)

end Diagram

end TetrominoDeposition.Ages
