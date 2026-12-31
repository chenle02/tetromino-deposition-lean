/-
Le Chen. The cap gives one deterministic connection at the terminal level. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.SteerPlan
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}

variable {a M H k K cap u θ r D w γ : ℝ} {i : ℕ} {P : SteerPlan a M H k K cap}

lemma reach_end (P : SteerPlan a M H k K cap) (hn : X.NoiseInput H)
    (hv : X.SpeedInput a γ M) (ha : 0 < a) (hM : 0 < M) (hH : 0 < H)
    (hc : 0 < k) (hcap : 0 < cap) (hu : |u| ≤ a) (hθ : 0 < θ)
    (hr : 0 ≤ r) (hD : 1 ≤ D) (i : ℕ) : X.Reach P u θ i r D (D/cap) := by
  let B := 1+k*steerCount P.J i/(2*cap)
  have hB : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  have hb := zero_lt_one.trans_le hB
  have hd := zero_lt_one.trans_le hD
  have hp := steeringNoiseCost_pos ha.le hM hH hB
  have ht := steeringNoiseCost_ge ha.le hM hH hB
  have hs : steeringNoiseCost a M H B ≤ P.C*steerSeries θ i :=
    (P.costs i).2.2.trans (mul_le_mul_of_nonneg_left (steerSeries_ge hθ i) P.hC.le)
  refine ⟨H*(B*D),⟨by positivity,?_⟩,_,⟨(mul_pos hp hd).le,mul_le_mul_of_nonneg_right hs hd.le⟩,
    0,fun x hx => ?_⟩
  · rw [← mul_assoc]
    exact mul_le_mul (ht.trans hs) (le_add_of_nonneg_left hr) hd.le (hp.le.trans hs)
  rw [sub_zero] at hx
  have hx' : |(x:ℝ)| ≤ B*D := by
    unfold B
    rw [add_mul,one_mul]
    refine hx.trans (le_add_of_nonneg_of_le hd.le (le_of_eq ?_))
    field_simp
  exact (steering_noise hn hv hu hH hB hD hx').trans (le_add_of_nonneg_right (by positivity))

end Diagram

end TetrominoDeposition.Ages
