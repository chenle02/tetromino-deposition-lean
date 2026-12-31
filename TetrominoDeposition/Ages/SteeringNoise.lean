/-
Le Chen. Restoring the slope and speed in the final connection. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.SteeringNoiseFlat
public import TetrominoDeposition.Ages.SlabScore
public import TetrominoDeposition.Ages.ScoreInput
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Ages.Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}
  {a γ M J B D u : ℝ} {x : ℤ}

def steeringNoiseCost (a M J B : ℝ) : ℝ := J*B*(M+a) + a*B + 48*(J*B) + 1

lemma steeringNoiseCost_ge (ha : 0 ≤ a) (hM : 0 < M) (hJ : 0 < J) (hB : 1 ≤ B) :
    J*B ≤ steeringNoiseCost a M J B := by
  have hB' := zero_lt_one.trans_le hB
  unfold steeringNoiseCost
  linarith only [mul_pos (mul_pos hJ hB') (add_pos_of_pos_of_nonneg hM ha),
    mul_nonneg ha hB'.le, mul_pos hJ hB']

lemma steeringNoiseCost_pos (ha : 0 ≤ a) (hM : 0 < M) (hJ : 0 < J) (hB : 1 ≤ B) :
    0 < steeringNoiseCost a M J B :=
  (mul_pos hJ (zero_lt_one.trans_le hB)).trans_le (steeringNoiseCost_ge ha hM hJ hB)

/-- One deterministic last interval serves every residual site in the prescribed box. -/
lemma steering_noise (hn : X.NoiseInput J) (hv : X.SpeedInput a γ M)
    (hu : |u| ≤ a) (hJ : 0 < J) (hB : 1 ≤ B) (hD : 1 ≤ D) (hx : |(x : ℝ)| ≤ B*D) :
    X.law.real {ω | ¬ ∃ q, X.HasScore 0 (J*(B*D)) u x 0 ω q ∧
      J*(B*D)*X.speed u - steeringNoiseCost a M J B * D ≤ q} ≤ 5/48 := by
  have hd := one_le_mul_of_one_le_of_one_le hB hD
  have hs : X.speed u ≤ M+a := by
    have h := (abs_le.mp (hv.2.2.2.1 u 0)).2
    rw [sub_zero] at h
    linarith only [h, hv.2.2.2.2.1, hu]
  have ht := mul_le_mul_of_nonneg_left hs (mul_nonneg hJ.le (zero_le_one.trans hd))
  have hx' : |u*(x:ℝ)| ≤ a*(B*D) := by
    rw [abs_mul]
    exact mul_le_mul hu hx (abs_nonneg _) ((abs_nonneg u).trans hu)
  refine (measureReal_mono ?_).trans (steering_noise_flat hn hJ hd hx)
  rintro ω hf ⟨q,hq,hlo⟩
  refine hf ⟨_, hq.tilt u, ?_⟩
  rw [sub_zero, Int.cast_zero, sub_zero]
  have he : steeringNoiseCost a M J B * D =
      J*(B*D)*(M+a) + a*(B*D) + 48*(J*(B*D)) + D := by
    unfold steeringNoiseCost
    ring
  linarith only [ht, he, (abs_le.mp hx').1, hlo, hD]

end TetrominoDeposition.Ages.Diagram
