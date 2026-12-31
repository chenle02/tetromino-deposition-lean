/-
Le Chen. The mean size of the score at the Brownian endpoint is at least of order s^(1/4) /
log²(2+s), from `uniformLog` and the passage to fraction zero. Book, E:power-first at α = 0.
-/
module

public import TetrominoDeposition.Mix.LogClosure
public import TetrominoDeposition.Mix.ZeroRaysTarget
public import TetrominoDeposition.Mix.ZeroScore
public import TetrominoDeposition.Mix.ScoreBias
public import TetrominoDeposition.Ages.ScoreSupplyClock
public import TetrominoDeposition.Speed.RaysPaths.Unbounded

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace TetrominoDeposition.Mix

open Ages

/-- The deviation of the score from any constant, with constants free of the fraction. -/
theorem score_lower.{v} (hl : UniformLog.{v}) : ∃ c s₀ : ℝ, 0 < c ∧ 1 ≤ s₀ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (s u a : ℝ), s₀ ≤ s →
      c * s^((1:ℝ)/4) * √(logGain X.α s) ≤ ∫ ω, |X.score 0 s u 0 ω - a| ∂X.law := by
  obtain ⟨c,s₀,hc,hs₀,hb⟩ := hl
  refine ⟨c/2,s₀,half_pos hc,hs₀,fun S _ X s u a hs => ?_⟩
  have h₁ := (hb S X s u hs).1
  have h₂ : X.fluct s u ≤ 2 * ∫ ω, |X.score 0 s u 0 ω - a| ∂X.law :=
    Speed.RaysPaths.deviation_le (ScoreSupply.score_int X s u) a
  linarith

/-- The gain is continuous in the fraction. -/
lemma gain_cont (s : ℝ) : Continuous fun β : unitInterval => √(logGain (β:ℝ) s) := by
  unfold logGain
  fun_prop

/-- The bound c s^(1/4) / log²(2+s) is not bounded. -/
lemma lower_unbounded {c : ℝ} (hc : 0 < c) :
    Tendsto (fun s : ℝ => c * s^((1:ℝ)/4) * √(logGain 0 s)) atTop atTop := by
  have hlog : (fun s : ℝ => Real.log (2+s)) =o[atTop] fun s => (2+s)^((1:ℝ)/16) :=
    (isLittleO_log_rpow_atTop (by norm_num)).comp_tendsto (tendsto_atTop_add_const_left _ 2 tendsto_id)
  have hb := hlog.bound (show (0:ℝ) < 1 by norm_num)
  have hg : Tendsto (fun s : ℝ => c/2 * s^((1:ℝ)/8)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).const_mul_atTop (by positivity)
  refine tendsto_atTop_mono' _ ?_ hg
  filter_upwards [hb,eventually_ge_atTop (2:ℝ)] with s h hs
  have hs0 : (0:ℝ) < s := by linarith
  have hL : 0 < Real.log (2+s) := Real.log_pos (by linarith)
  have hq : √(logGain 0 s) = 1/Real.log (2+s)^2 := by
    rw [logGain,zero_div,zero_add,show 1/Real.log (2+s)^4 = (1/Real.log (2+s)^2)^2 by ring]
    exact Real.sqrt_sq (by positivity)
  have h2 : Real.log (2+s)^2 ≤ 2 * s^((1:ℝ)/8) := by
    rw [Real.norm_of_nonneg hL.le,Real.norm_of_nonneg (by positivity),one_mul] at h
    have h4 : ((2+s)^((1:ℝ)/16))^2 = (2+s)^((1:ℝ)/8) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul (by linarith)]; norm_num
    calc
      _ ≤ ((2+s)^((1:ℝ)/16))^2 := pow_le_pow_left₀ hL.le h 2
      _ = (2+s)^((1:ℝ)/8) := h4
      _ ≤ (2*s)^((1:ℝ)/8) := Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      _ = 2^((1:ℝ)/8) * s^((1:ℝ)/8) := Real.mul_rpow (by norm_num) hs0.le
      _ ≤ _ := by
        have : (2:ℝ)^((1:ℝ)/8) ≤ 2^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        rw [Real.rpow_one] at this
        exact mul_le_mul_of_nonneg_right this (by positivity)
  have he : s^((1:ℝ)/4) = s^((1:ℝ)/8) * s^((1:ℝ)/8) := by
    rw [← Real.rpow_add hs0]; norm_num
  rw [hq,mul_one_div,le_div_iff₀ (by positivity),he]
  have hp : 0 ≤ c/2 * s^((1:ℝ)/8) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h2 hp]

namespace ZeroPaths
open Graphical (Counts Time)
open ZeroRays

variable {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
  {N : S → Counts} {W : S → Noise}

/-- E:power-first at α = 0, around any constant. -/
theorem straight_lower : ∃ c s₀ : ℝ, 0 < c ∧ 1 ≤ s₀ ∧
    ∀ (S : Type*) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
      (N : S → Counts) (W : S → Noise), BrownianClocks P N W → ∀ (s : Time) (v a : ℝ), s₀ ≤ s →
      c * (s:ℝ)^((1:ℝ)/4) * √(logGain 0 s) ≤ ∫ ω, |straight (N ω) (W ω) v 0 0 s - a| ∂P := by
  obtain ⟨c,s₀,hc,hs₀,hb⟩ := score_lower uniformLog.{0}
  refine ⟨c,s₀,hc,hs₀,fun S _ P _ N W h s v a hs => ?_⟩
  have ht := ZeroScore.transfer (α := 0) (P := P) (N := N) (W := W) (fun _ : Fin 1 => v)
    (fun _ => 0) s (F := fun x => -|x 0 - a|) (by fun_prop) (C := 1+|a|) (p := 1)
    (fun x => by
      have := norm_le_pi_norm x 0
      rw [Real.norm_eq_abs] at this
      rw [abs_neg,abs_abs,pow_one]
      nlinarith [abs_sub (x 0) a,abs_nonneg a,norm_nonneg x,mul_nonneg (abs_nonneg a) (norm_nonneg x)])
    (R := fun β => -(c * (s:ℝ)^((1:ℝ)/4) * √(logGain (β:ℝ) s)))
    ((continuous_const.mul (gain_cont s)).neg)
    (fun S _ X => by rw [integral_neg]; exact neg_le_neg (hb S X s v a hs))
    (Frac.brownian_mix h)
  rw [integral_neg] at ht
  have := neg_le_neg_iff.mp ht
  simpa [straight,Frac.value] using this

/-- The mean size at every slope is unbounded. -/
theorem mean_unbounded (h : BrownianClocks P N W) (g : ℝ → ℝ) (b : ℝ) :
    ¬ BddAbove (scoreMean g P N W b '' Ici 0) := by
  obtain ⟨c,s₀,hc,hs₀,hb⟩ := straight_lower
  rintro ⟨M,hM⟩
  obtain ⟨s,hs,hs'⟩ := ((lower_unbounded hc).eventually_gt_atTop M |>.and
    (eventually_ge_atTop s₀)).exists
  have h0 : 0 ≤ s := by linarith
  have := hb S P N W h s.toNNReal b (s * g b) (by rwa [Real.coe_toNNReal s h0])
  rw [Real.coe_toNNReal s h0] at this
  exact absurd (hs.trans_le (this.trans (hM (mem_image_of_mem _ h0)))) (lt_irrefl _)

end ZeroPaths

end TetrominoDeposition.Mix
