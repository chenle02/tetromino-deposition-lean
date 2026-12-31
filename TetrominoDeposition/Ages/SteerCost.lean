/-
Le Chen. Cubic bounds for the steering intervals and final connection. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.SteerGridCount
public import TetrominoDeposition.Ages.SteeringNoise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ages.Diagram

lemma steeringNoiseCost_scale {a M H B B' t : ℝ}
    (ha : 0 < a) (hM : 0 < M) (hH : 0 < H) (ht : 1 ≤ t) (hb : B ≤ B'*t) :
    steeringNoiseCost a M H B ≤ steeringNoiseCost a M H B' * t := by
  have hk : 0 ≤ H*(M+a) + a + 48*H := by positivity
  unfold steeringNoiseCost
  linarith only [mul_le_mul_of_nonneg_left hb hk, ht]

/-- The count and the radius of the final connection grow quadratically.
The linear score allowance per interval adds a third power of the level. -/
lemma steer_cost {a M H c cap L : ℝ} (ha : 0 < a) (hM : 0 < M) (hH : 0 < H)
    (hc : 0 < c) (hcap : 0 < cap) (hL : 1 ≤ L) (J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ i : ℕ,
      let n : ℝ := steerCount J i
      let B := 1+c*n/(2*cap)
      n ≤ C*((i:ℝ)+1)^3 ∧ n*(L*(i+1)) ≤ C*((i:ℝ)+1)^3 ∧
      steeringNoiseCost a M H B ≤ C*((i:ℝ)+1)^3 := by
  let B₀ := 1+c*J/(2*cap)
  let C := max (J*L) (steeringNoiseCost a M H B₀)
  have hB₀ : 1 ≤ B₀ := le_add_of_nonneg_right (by positivity)
  have hCJ : J*L ≤ C := le_max_left _ _
  have hCB : steeringNoiseCost a M H B₀ ≤ C := le_max_right _ _
  refine ⟨C, (steeringNoiseCost_pos ha.le hM hH hB₀).trans_le hCB, fun i => ?_⟩
  let t := (i:ℝ)+1
  have ht : 1 ≤ t := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have ht₃ : 1 ≤ t^3 := one_le_pow₀ ht
  have hp := zero_le_one.trans ht₃
  have hn : (steerCount J i : ℝ) ≤ J*t^3 := by
    rw [steerCount_cast]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by decide : 2 ≤ 3)) (Nat.cast_nonneg _)
  refine ⟨hn.trans (mul_le_mul_of_nonneg_right
    ((le_mul_of_one_le_right (Nat.cast_nonneg _) hL).trans hCJ) hp), ?_, ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hCJ hp)
    rw [steerCount_cast]
    exact le_of_eq (by ring)
  refine le_trans (steeringNoiseCost_scale ha hM hH ht₃ ?_) (mul_le_mul_of_nonneg_right hCB hp)
  have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn hc.le)
    (show 0 ≤ 2*cap by positivity)
  exact (add_le_add ht₃ h).trans_eq (by unfold B₀; ring)

end TetrominoDeposition.Ages.Diagram
