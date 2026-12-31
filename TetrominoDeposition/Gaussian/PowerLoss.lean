/-
Le Chen. Choose the walk moment order and absorb the smoothing logarithm. Book, Chapter 16.
The comparison follows sections 32 and 38 of the all-sticky draft directed by James Stephens.
-/
module

public import TetrominoDeposition.Gaussian.BlockScale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Gaussian

open Graphical

lemma replacement_moment {β : ℝ} (hb : 0 < β) :
    ∃ p : ℕ, p ≠ 0 ∧ ∀ n : ℕ, 1 ≤ n → (n:ℝ) * ((n:ℝ)^(-β/300))^p ≤ 1 := by
  obtain ⟨p,hp⟩ := exists_nat_gt (300/β)
  have hp' : (0:ℝ) < p := lt_trans (by positivity) hp
  refine ⟨p,(Nat.cast_pos.mp hp').ne',?_⟩
  intro n hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n),mul_comm,
    ← Real.rpow_add_one (zero_lt_one.trans_le hn').ne']
  exact Real.rpow_le_one_of_one_le_of_nonpos hn'
    (by linarith only [(div_lt_iff₀ hb).mp hp])

lemma replacement_power {β A : ℝ} (hb : 0 < β) (ha : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (A + 2 * Real.log (3*(n:ℝ))) * (Real.sqrt n * (n:ℝ)^(-β/300)) ≤
        C * Real.sqrt n * (n:ℝ)^(-(β/600)) := by
  let a := β/600
  have h : 0 < a := by unfold a; positivity
  refine ⟨A + 2 * ((3:ℝ)^a/a),by positivity,?_⟩
  intro n hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn'
  have hl : Real.log (3*(n:ℝ)) ≤ ((3:ℝ)^a/a) * (n:ℝ)^a := by
    refine (Real.log_le_rpow_div (by positivity) h).trans_eq ?_
    rw [Real.mul_rpow (by norm_num) hn₀.le,div_mul_eq_mul_div]
  have hu : A ≤ A * (n:ℝ)^a := le_mul_of_one_le_right ha.le
    (Real.one_le_rpow hn' h.le)
  have he : (n:ℝ)^a * (n:ℝ)^(-β/300) = (n:ℝ)^(-(β/600)) := by
    rw [← Real.rpow_add hn₀,show a + -β/300 = -(β/600) by unfold a; ring]
  refine (mul_le_mul_of_nonneg_right
    (add_le_add hu (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 2)))
    (show 0 ≤ Real.sqrt n * (n:ℝ)^(-β/300) by positivity)).trans_eq ?_
  rw [← he]
  ring

end TetrominoDeposition.Gaussian
