/-
Le Chen. T:exit-up. Comparison on a compact interval by subdividing it
into equal short steps. The same comparison serves X2b and X2f.
-/
module

public import TetrominoDeposition.Mix.BandClose

@[expose] public section
set_option autoImplicit false
open scoped NNReal

namespace TetrominoDeposition.Later.Crossover.Parts.Steps

open Graphical (Time)

theorem mesh_compare (F B : Time → ℝ) {δ : ℝ} (hδ : 0 < δ) {T : Time}
    (step : ∀ s d : Time, 0 < d → (d : ℝ) ≤ δ → s + d ≤ T →
      |F (s + d) - F s| ≤ B (s + d) - B s)
    {s t : Time} (hst : s ≤ t) (ht : t ≤ T) :
    |F t - F s| ≤ B t - B s := by
  rcases hst.eq_or_lt with rfl | hst
  · simp
  obtain ⟨m, d, hd, hdδ, hm⟩ := Mix.mesh_steps (tsub_pos_of_lt hst) hδ
  have last : s + (m : Time) * d = t := by rw [hm, add_tsub_cancel_of_le hst.le]
  have seq (k : ℕ) (hk : k ≤ m) :
      |F (s + k * d) - F s| ≤ B (s + k * d) - B s := by
    induction k with
    | zero => simp
    | succ k ih =>
      have le : s + ((k+1 : ℕ) : Time) * d ≤ T := by
        refine le_trans ?_ (last.le.trans ht)
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) bot_le)
      rw [Mix.step_time, ← add_assoc] at le ⊢
      have hs := step (s + k * d) d hd hdδ le
      specialize ih (Nat.le_of_succ_le hk)
      exact (abs_sub_le _ (F (s + k * d)) _).trans ((add_le_add hs ih).trans_eq (by ring))
  simpa only [last] using seq m le_rfl

end TetrominoDeposition.Later.Crossover.Parts.Steps
