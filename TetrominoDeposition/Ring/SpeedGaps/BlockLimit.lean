/-
Le Chen. From gains in finite blocks to a speed gap. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.SpeedGaps.Target
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

open Filter
open scoped Topology NNReal

namespace TetrominoDeposition.Ring.SpeedGaps

open Graphical

/-- One term in the telescope changes only the next block. -/
lemma telescope {k : ℕ} {m : ℕ → ℝ} {g : ℝ}
    (h : ∀ j, j < k → g ≤ m (j+1) - m j) :
    (k : ℝ) * g ≤ m k - m 0 := by
  have ht := Finset.sum_le_sum (s := Finset.range k) fun j hj =>
    h j (Finset.mem_range.mp hj)
  simpa only [Finset.sum_range_sub, Finset.sum_const, Finset.card_range, nsmul_eq_mul] using ht

/-- At fixed width let the number of blocks tend to infinity before
using the upper bound on a block's duration. -/
lemma speed_of_gain {F G : Time → ℝ} {small large T c A : ℝ} {d : Time}
    (hd : 0 < (d : ℝ)) (hdt : (d : ℝ) ≤ 3 * T) (hc : 0 < c) (hA : 0 ≤ A)
    (hf : Tendsto (fun t : Time => F t / (t : ℝ)) atTop (𝓝 small))
    (hg : Tendsto (fun t : Time => G t / (t : ℝ)) atTop (𝓝 large))
    (h : ∀ k : ℕ, 0 < k → (k : ℝ) * (c * A) ≤ G (k * d) - F (k * d)) :
    (c / 3) * (A / T) ≤ large - small := by
  have hT : 0 < T := by linarith
  have ht : Tendsto (fun k : ℕ => (k : Time) * d) atTop atTop := by
    apply NNReal.tendsto_coe_atTop.mp
    simpa only [NNReal.coe_mul, NNReal.coe_natCast] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hd
  calc
    _ = c * A / (3 * T) := div_mul_div_comm _ _ _ _
    _ ≤ c * A / (d : ℝ) := div_le_div_of_nonneg_left (by positivity) hd hdt
    _ ≤ large - small := by
      refine ge_of_tendsto ((hg.sub hf).comp ht) ?_
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
      have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      change c * A / (d : ℝ) ≤ G (k * d) / ((k * d : Time) : ℝ) -
        F (k * d) / ((k * d : Time) : ℝ)
      rw [← sub_div, NNReal.coe_mul, NNReal.coe_natCast, le_div_iff₀ (mul_pos hk' hd)]
      rw [← mul_assoc, mul_right_comm, div_mul_cancel₀ _ hd.ne', mul_comm]
      exact h k hk

end TetrominoDeposition.Ring.SpeedGaps
