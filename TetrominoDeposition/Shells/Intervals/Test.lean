/-
Le Chen. The size test keeps every velocity of the descent in the cone. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.ScaleRatios

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Intervals

open Variables (Scales)

variable {S : Scales} {v : ℝ → ℝ}

/-- W_l/l decreases, up to equality, from the threshold on. -/
lemma slope_le (f : S.Physical v) {s l G : ℝ} (hs : S.t₀ ≤ s) (hl : s ≤ l)
    (h : G * S.W s ≤ s) (hG : 0 ≤ G) : G * S.W l ≤ l := by
  have hs0 := f.t₀_pos.trans_le hs
  calc G * S.W l ≤ G * (l/s * S.W s) := mul_le_mul_of_nonneg_left (f.upperWidth hs hl) hG
    _ = l/s * (G * S.W s) := by ring
    _ ≤ l/s * s := mul_le_mul_of_nonneg_left h (div_nonneg (hs0.le.trans hl) hs0.le)
    _ = l := div_mul_cancel₀ _ hs0.ne'

/-- If n(1-2b) ≥ k, then C L^n ≤ s for a large C gives G L^k W_s ≤ s. -/
lemma size_test (f : S.Physical v) {k n : ℕ} (hk : (k:ℝ) ≤ n*(1-2*S.b)) (G : ℝ) (hG : 0 ≤ G) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ L s : ℝ, 1 ≤ L → S.t₀ ≤ s → C*L^n ≤ s → G*L^k * S.W s ≤ s := by
  have ht := f.t₀_pos
  have hr : 0 < 1-2*S.b := by linarith [f.b_lt]
  let H := G * ((S.R * (1/S.t₀)^S.b)^2 * S.W S.t₀)
  have hH : 0 ≤ H := by
    have := f.W_pos ht
    positivity
  let C := (H+1)^(1/(1-2*S.b))
  refine ⟨C, Real.one_le_rpow (by linarith) (by positivity), fun L s hL hs h => ?_⟩
  have hs0 := ht.trans_le hs
  have hL0 : 0 < L := by linarith
  have h1 : (H+1) * L^k ≤ s^(1-2*S.b) := by
    calc (H+1) * L^k ≤ (H+1) * L^((n:ℝ)*(1-2*S.b)) := by
          rw [← Real.rpow_natCast]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL hk) (by linarith)
      _ = (C*L^n)^(1-2*S.b) := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast L n,
            ← Real.rpow_mul hL0.le, ← Real.rpow_mul (by linarith),
            one_div_mul_cancel hr.ne', Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) h hr.le
  have h2 : S.W s ≤ (S.R * (1/S.t₀)^S.b)^2 * S.W S.t₀ * s^(2*S.b) := by
    refine (f.smallWidth le_rfl hs).trans_eq ?_
    rw [div_eq_mul_one_div, Real.mul_rpow hs0.le (by positivity),
      show s^(2*S.b) = (s^S.b)^2 by rw [← Real.rpow_mul_natCast hs0.le]; push_cast; ring_nf]
    ring
  calc G*L^k * S.W s ≤ G*L^k * ((S.R * (1/S.t₀)^S.b)^2 * S.W S.t₀ * s^(2*S.b)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = H*L^k * s^(2*S.b) := by simp only [H]; ring
    _ ≤ s^(1-2*S.b) * s^(2*S.b) := by
        refine mul_le_mul_of_nonneg_right (le_trans ?_ h1) (by positivity)
        gcongr; linarith
    _ = s := by rw [← Real.rpow_add hs0]; simp

end TetrominoDeposition.Shells.Intervals
