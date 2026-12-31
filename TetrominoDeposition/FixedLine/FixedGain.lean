/-
Le Chen. T:fixed-gain, proved from Clauses 1 and 5 of T:mix-order in physical units. This is
not the book's route.
-/
module

public import TetrominoDeposition.FixedLine.FixedGainTarget
public import TetrominoDeposition.Mix.OrderTarget
import TetrominoDeposition.Cell.FlatScore
import TetrominoDeposition.Mix.MixOrder
import TetrominoDeposition.Mix.SpeedBridge

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.FixedLine

universe u

/-- The square of the mean absolute deviation is at most the variance. -/
lemma mean_abs_sq {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    {X : S → ℝ} (hX : MemLp X 2 P) :
    (∫ ω, |X ω - ∫ w, X w ∂P| ∂P) ^ 2 ≤ variance X P := by
  have hf : MemLp (fun ω => |X ω - ∫ w, X w ∂P|) 2 P := (hX.sub (memLp_const _)).abs
  have h0 := variance_nonneg (fun ω => |X ω - ∫ w, X w ∂P|) P
  rw [variance_eq_sub hf] at h0
  rw [variance_eq_integral hX.aemeasurable]
  simp only [Pi.pow_apply, sq_abs] at h0
  linarith

/-- The mean absolute deviation of k X - m, for k ≥ 0. -/
lemma mean_abs_affine {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    {X Y : S → ℝ} {k m : ℝ} (hk : 0 ≤ k) (hX : Integrable X P)
    (h : ∀ᵐ ω ∂P, Y ω = k * X ω - m) :
    ∫ ω, |Y ω - ∫ w, Y w ∂P| ∂P = k * ∫ ω, |X ω - ∫ w, X w ∂P| ∂P := by
  have e : ∫ w, Y w ∂P = k * (∫ w, X w ∂P) - m := by
    rw [integral_congr_ae h, integral_sub (hX.const_mul k) (integrable_const m),
      integral_const_mul]
    simp
  rw [e, ← integral_const_mul k fun ω => |X ω - ∫ w, X w ∂P|]
  refine integral_congr_ae ?_
  filter_upwards [h] with ω hω
  rw [hω, show k * X ω - m - (k * (∫ w, X w ∂P) - m) = k * (X ω - ∫ w, X w ∂P) by ring,
    abs_mul, abs_of_nonneg hk]

/-- The flat heights give a score: √α H_t(0) less a constant is the flat score at s = α t. -/
lemma score_of_flat {S : Type u} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    {N : S → ℤ → ℝ≥0 → ℕ} {B : S → ℤ × ℕ → Bool} {α : unitInterval} (hα : 0 < (α : ℝ))
    (hm : MarkedClocks α P N B) {H : S → ℤ → ℝ≥0 → ℕ} (hH : FlatSolution P N B H) :
    ∃ G : S → ℝ≥0 → ℝ, Mix.IsScore α 0 P G ∧ ∀ t : ℝ≥0, ∃ m : ℝ, ∀ᵐ ω ∂P,
      G ω (unitInterval.toNNReal α * t) = √(α : ℝ) * (H ω 0 t : ℝ) - m := by
  obtain ⟨K, hK, -⟩ := Mix.SpeedBridge.line_heights hm 0
  let e := unitInterval.toNNReal α
  have he : 0 < e := NNReal.coe_pos.1 hα
  refine ⟨fun ω s => √(α : ℝ) * K ω 0 (s / e) - √(α : ℝ) * (1 - α) * s / α,
    .inl ⟨hα, N, B, K, hm, by rwa [zero_div], fun _ _ => rfl⟩, fun t =>
    ⟨√(α : ℝ) * (1 - α) * (e * t : ℝ≥0) / α, ?_⟩⟩
  filter_upwards [Mix.SpeedBridge.line_score hm hK, Cell.flat_score hm hH] with ω a b
  rw [b 0 t, ← a t]
  change √(α : ℝ) * K ω 0 (e * t / e) - _ = _ - _
  rw [mul_div_cancel_left₀ t he.ne']

/-- **T:fixed-gain**, at every universe. -/
theorem fixedGain : FixedGainTarget.{u} := by
  obtain ⟨models, c, C, s₀, h₀, hc, -, hs₀, -, one, -, -, -, five, -⟩ := Mix.mixOrder.{u}
  intro α hα
  obtain ⟨g, -, five⟩ := five α
  have hd : 0 < √(α : ℝ) := Real.sqrt_pos.2 hα
  have hk : 0 < c * (α : ℝ) ^ (1 / 3 : ℝ) / √(α : ℝ) := by positivity
  refine ⟨(models α).1, fun S _ P _ N B hm => ((models α).2.2.1 S P N B hm).1,
    c * (α : ℝ) ^ (1 / 3 : ℝ) / √(α : ℝ), s₀ / α, hk, ?_⟩
  intro S _ P _ N B hm H hH t ht X
  have m : MemLp X 2 P := (one α S P N B hm H hH t).1
  have hs : s₀ ≤ (α : ℝ) * t := by rwa [div_le_iff₀' hα] at ht
  have t1 : (1 : ℝ) ≤ t := by nlinarith [α.2.2, t.2, hs₀.trans hs]
  have t0 : (0 : ℝ) ≤ t := t.2
  obtain ⟨G, hG, at_time⟩ := score_of_flat hα hm hH
  obtain ⟨b, hb⟩ := at_time t
  have low := (five S P G hG (unitInterval.toNNReal α * t) hs).2.1
  rw [mean_abs_affine hd.le (m.integrable one_le_two) hb] at low
  have first : c * (α : ℝ) ^ (1 / 3 : ℝ) / √(α : ℝ) * (t : ℝ) ^ (1 / 4 : ℝ) ≤
      ∫ ω, |X ω - ∫ w, X w ∂P| ∂P := by
    rw [div_mul_eq_mul_div, div_le_iff₀' hd]
    refine le_trans ?_ low
    change _ ≤ c * ((α : ℝ) * t) ^ (1 / 3 : ℝ)
    rw [Real.mul_rpow hα.le t0, mul_assoc]
    have p := Real.rpow_le_rpow_of_exponent_le t1 (show (1 / 4 : ℝ) ≤ 1 / 3 by norm_num)
    gcongr
  refine ⟨m, first, ?_⟩
  have sq := pow_le_pow_left₀ (by positivity) first 2
  have e : ((t : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = √(t : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul t0, Real.sqrt_eq_rpow]
    norm_num
  rw [mul_pow, e] at sq
  exact sq.trans (mean_abs_sq m)

end TetrominoDeposition.FixedLine
