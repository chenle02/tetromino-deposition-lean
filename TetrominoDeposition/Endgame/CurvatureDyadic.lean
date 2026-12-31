/-
Le Chen. The cost of doubling a covariance radius. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.CurvatureTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame.Curvature

open Graphical Cell

/-- The unspent part of a geometric bound pays for all later steps. -/
lemma doubling_limit {K E : ℕ → ℝ} {L : ℝ} {r : ℕ} (hr : 0 < r)
    (hl : Tendsto K atTop (𝓝 L)) (he : ∀ n, r ≤ n → 0 ≤ E n)
    (hstep : ∀ n, r ≤ n → |K (2*n) - K n| + 2 * E (2*n) ≤ 2 * E n) :
    |L - K r| ≤ 2 * E r := by
  have hg (n : ℕ) : r ≤ 2^n*r := Nat.le_mul_of_pos_left r (by positivity)
  have h (n : ℕ) : |K (2^n*r) - K r| + 2 * E (2^n*r) ≤ 2 * E r := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      linarith only [ih, hstep _ (hg n), abs_sub_le (K (2*(2^n*r))) (K (2^n*r)) (K r)]
  have ht : Tendsto (fun n : ℕ => 2^n*r) atTop atTop :=
    tendsto_atTop_mono (fun n => (show n ≤ 2^n from Nat.lt_two_pow_self.le).trans
      (Nat.le_mul_of_pos_right _ hr)) tendsto_id
  apply le_of_tendsto (((hl.comp ht).sub (tendsto_const_nhds (x := K r))).abs)
  filter_upwards with n
  exact (le_add_of_nonneg_right (mul_nonneg (by norm_num) (he _ (hg n)))).trans (h n)

lemma double_decay {a M : ℝ} (ha : 0 < a) (hM : 0 < M) :
    (2*a) ^ (-M-1) ≤ a ^ (-M-1) / 2 := by
  rw [Real.rpow_sub_one (by positivity : 2*a ≠ 0), Real.rpow_sub_one ha.ne',
    ← div_mul_eq_div_div_swap]
  exact div_le_div_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos ha (by linarith) (by linarith)) (by positivity)

/-- Two powers of decay beyond the requested order absorb the factor r
and the geometric sum. -/
lemma sum_doublings {K : ℕ → ℝ} {L B M C : ℝ}
    (hB : 0 < B) (hM : 0 < M) (hC : 0 < C) (hl : Tendsto K atTop (𝓝 L))
    (hd : ∀ n : ℕ, B^2 ≤ (n : ℝ) →
      |K (2*n) - K n| ≤ C * B * n * ((n : ℝ) / B^2) ^ (-(M+2)))
    (r : ℕ) (hr : B^2 ≤ (r : ℝ)) :
    |L - K r| ≤ 2*C * B^3 * ((r : ℝ) / B^2) ^ (-M) := by
  let E (n : ℕ) := C * B^3 * ((n : ℝ) / B^2) ^ (-M-1)
  have hp : 0 < (r : ℝ) := lt_of_lt_of_le (by positivity) hr
  have hr' : 0 < r := by exact_mod_cast hp
  have hs (n : ℕ) (hn : r ≤ n) :
      |K (2*n) - K n| + 2 * E (2*n) ≤ 2 * E n := by
    have hn' : B^2 ≤ (n : ℝ) := hr.trans (by exact_mod_cast hn)
    have ha : 0 < (n : ℝ) / B^2 := lt_of_lt_of_le zero_lt_one
      ((one_le_div (by positivity)).mpr hn')
    have h₁ : |K (2*n) - K n| ≤ E n := by
      apply (hd n hn').trans_eq
      dsimp [E]
      rw [show -(M+2) = (-M-1)-1 by ring, Real.rpow_sub_one ha.ne']
      have hn0 := hr'.trans_le hn
      field_simp
    have h₂ : E (2*n) ≤ E n / 2 := by
      dsimp [E]
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (double_decay ha hM) (by positivity)
    linarith only [h₁, h₂]
  refine (doubling_limit hr' hl (fun n _ => by unfold E; positivity) hs).trans ?_
  dsimp [E]
  rw [← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le ((one_le_div (by positivity)).mpr hr) (by linarith))
    (by positivity)

end TetrominoDeposition.Endgame.Curvature
