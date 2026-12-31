/-
Le Chen. Piece a of T:exit-up: the change of clock. The variance of the flat heights at a
positive fraction, on the clock s = α t, is the variance of a flat score. Both envelopes of
L:exit-band pass to this clock, the variance is that of the flat noise flow with reward √α,
and at every fixed s it converges to the variance of the Brownian model. The target is
`Parts.ClockTransfer`. Book, Chapter 12.
-/
module

public import TetrominoDeposition.Later.ExitUp.SplitTarget
import TetrominoDeposition.Mix.BandPhysical
import TetrominoDeposition.Mix.FractionZero
import TetrominoDeposition.Mix.Frac.Speed
import TetrominoDeposition.Mix.Models

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Later.Crossover.Parts

open Graphical (Counts Time)

universe u

/-! ### Flat heights as a score. The first three lemmas are private copies of `leftLim_cast`,
`flat_line` and `flat_heights` of Goe/VarianceClosure.lean, whose imports are not needed here. -/

private lemma cast_left {f : ℝ≥0 → ℕ} (hf : IsCadlag f) (t : ℝ≥0) :
    leftLim (fun s => (f s : ℝ)) t = (leftLim f t : ℕ) := by
  rcases eq_or_neBot (𝓝[<] t) with h | h
  · rw [leftLim_eq_of_eq_bot _ h, leftLim_eq_of_eq_bot _ h]
  · exact leftLim_eq_of_tendsto
      ((continuous_of_discreteTopology (f := fun n : ℕ => (n : ℝ))).tendsto _ |>.comp
        (tendsto_leftLim_of_tendsto (hf.tendsto_nhdsLT t)))

private lemma cast_path {n : ℤ → ℝ≥0 → ℕ} {b : ℤ × ℕ → Bool} {h : ℤ → ℝ≥0 → ℕ}
    (hp : FlatPath n b h) : Mix.LinePath n b 0 fun i t => (h i t : ℝ) := by
  intro i
  obtain ⟨h0, hc, hq, hr⟩ := hp i
  refine ⟨by simp [h0], hc.continuous_comp (g := fun n : ℕ => (n : ℝ))
    continuous_of_discreteTopology, fun s t hst e => congrArg _ (hq s t hst e),
    fun t ht hl => ?_⟩
  have e : h i t = _ := hr t ht hl
  rw [cast_left (hp (i - 1)).2.1, cast_left hc, cast_left (hp (i + 1)).2.1]
  change (h i t : ℝ) = _
  rw [e, Mix.realUpdate]
  split_ifs <;> push_cast <;> rfl

private lemma cast_heights {S : Type*} [MeasurableSpace S] {P : Measure S}
    {N : S → ℤ → ℝ≥0 → ℕ} {B : S → ℤ × ℕ → Bool} {H : S → ℤ → ℝ≥0 → ℕ}
    (hH : FlatSolution P N B H) : Mix.LineHeights P N B 0 fun ω i t => (H ω i t : ℝ) :=
  ⟨fun i t => measurable_from_top.comp (hH.1 i t).1, hH.2.mono fun _ hω => cast_path hω.2.1⟩

/-- A curve on the sticky clock is the variance of a square integrable flat score. -/
private def ScoreCurve (α : unitInterval) (F : ℝ≥0 → ℝ) : Prop :=
  ∃ (S : Type u) (_ : MeasurableSpace S) (P : Measure S) (_ : IsProbabilityMeasure P)
    (G : S → ℝ≥0 → ℝ), Mix.IsScore α 0 P G ∧
      ∀ s, MemLp (fun ω => G ω s) 2 P ∧ F s = variance (fun ω => G ω s) P

private lemma physical_curve {α : unitInterval} (hα : 0 < (α : ℝ)) {V : ℝ≥0 → ℝ}
    (h : IsPhysicalVariance.{u} α V) : ScoreCurve.{u} α (scaledCurve α V) := by
  obtain ⟨S, m, P, hP, N, B, H, hm, hH, e⟩ := h
  refine ⟨S, m, P, hP, fun ω s => √(α : ℝ) * (H ω 0 (s / unitInterval.toNNReal α) : ℝ) -
    √(α : ℝ) * (1 - α) * s / α, .inl ⟨hα, N, B, fun ω i t => (H ω i t : ℝ), hm, ?_,
    fun _ _ => rfl⟩, fun s => ?_⟩
  · rw [zero_div]
    exact cast_heights hH
  · have L := (Mix.exitBand.{u} α S P N B hm H hH (s / unitInterval.toNNReal α)).1
    refine ⟨(L.const_mul _).sub (memLp_const _), ?_⟩
    rw [variance_sub_const (L.aestronglyMeasurable.const_mul _), variance_const_mul,
      Real.sq_sqrt hα.le, scaledCurve, e]

/-- A trajectory of the noise model from the zero profile is the flat noise flow. -/
private lemma path_flat {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    {r : ℝ} {N : S → Counts} {W : S → Mix.Noise} (h : Mix.StickyNoise P N W)
    {H : S → ℤ → Time → ℝ} (hH : ∀ᵐ ω ∂P, Mix.NoisePath r (N ω) (W ω) (fun _ => 0) (H ω))
    (s : Time) : (fun ω => H ω 0 s) =ᵐ[P] Mix.flat r N W 0 s := by
  obtain ⟨U, -, hU⟩ := Mix.noiseConstruction r
  filter_upwards [hH, (Graphical.depth_and_good h.clocks).2, h.cadlag] with ω p hn hw
  have u := (hU (N ω) hn (W ω) hw (fun _ => 0)).2.1
  exact congrFun (congrFun ((u _ p).trans (u _ (Mix.flow_path hn hw r fun _ => 0)).symm) 0) s

/-- The physical curve is the variance of the flat noise flow with reward √α. -/
private lemma physical_flat {α : unitInterval} (hα : 0 < (α : ℝ)) {V : ℝ≥0 → ℝ}
    (h : IsPhysicalVariance.{u} α V) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
      ∃ (N : Ω → Counts) (W : Ω → Mix.Noise),
        Mix.CentredNoise (1 - √(α : ℝ) ^ 2) P N W ∧
          scaledCurve α V = flatVariance √(α : ℝ) P N W := by
  obtain ⟨S, m, P, hP, N, B, H, hm, hH, e⟩ := h
  let X : Ages.Diagram S := ⟨α, hα, P, hP, N, B, hm⟩
  obtain ⟨noise, path⟩ := Mix.Bridge.stickyBridge S X
  refine ⟨S, m, P, hP, Mix.eClocks X, Mix.sNoise X, ?_, funext fun s => ?_⟩
  · rw [Real.sq_sqrt hα.le]
    exact noise
  have L := (Mix.exitBand.{u} α S P N B hm H hH (s / unitInterval.toNNReal α)).1
  have ht : (α : ℝ) * ((s / unitInterval.toNNReal α : ℝ≥0) : ℝ) = s := by
    rw [NNReal.coe_div, unitInterval.coe_toNNReal, mul_div_cancel₀ _ hα.ne']
  have ev := Mix.flat_evolve hm hH hα (s / unitInterval.toNNReal α)
  rw [ht] at ev
  have fl := path_flat (r := √(α : ℝ)) (H := fun ω y s => X.evolve s (fun _ => 0) ω y) noise.1
    (path.mono fun ω hω => hω.1 _) s
  rw [flatVariance, ← variance_congr (fl : _ =ᵐ[P] _), variance_congr ev,
    variance_sub_const (L.aestronglyMeasurable.const_mul _), variance_const_mul, scaledCurve, e]
  exact congrArg (· * _) (Real.sq_sqrt hα.le).symm

/-- The Brownian model is the noise model with reward zero. -/
private lemma brownian_curve {U : ℝ≥0 → ℝ} (h : IsBrownianVariance.{u} U) :
    ScoreCurve.{u} 0 U ∧ varianceEnvelopes U ∧
      ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
        ∃ (N : Ω → Counts) (W : Ω → Mix.Noise),
          Mix.BrownianClocks P N W ∧ U = flatVariance 0 P N W := by
  obtain ⟨S, m, P, hP, N, W, H, hb, hH, e⟩ := h
  have noise := (Mix.Frac.brownian_mix hb).toCentredNoise
  have path : ∀ᵐ ω ∂P, Mix.NoisePath 0 (N ω) (W ω) (fun _ => 0) (H ω) :=
    hH.2.mono fun ω p => by simpa using (Mix.brownianPath_iff _ _ _ _).1 p
  have band := Mix.stickyBand.{u} 0 le_rfl zero_le_one S P N W (by simpa using noise) H path 0
  refine ⟨⟨S, m, P, hP, fun ω s => H ω 0 s, .inr ⟨rfl, N, W, H, hb, hH, fun _ _ => rfl⟩,
    fun s => ⟨(band s).1, e s⟩⟩, fun s => ?_, S, m, P, hP, N, W, hb, funext fun s => ?_⟩
  · rw [e s]
    exact (band s).2
  · rw [e s, flatVariance, variance_congr (path_flat noise.toStickyNoise path s)]

/-- Both envelopes at a positive fraction, on the sticky clock. -/
private lemma physical_band {α : unitInterval} (hα : 0 < (α : ℝ)) {V : ℝ≥0 → ℝ}
    (h : IsPhysicalVariance.{u} α V) : varianceEnvelopes (scaledCurve α V) := by
  intro s
  obtain ⟨S, m, P, hP, N, B, H, hm, hH, e⟩ := h
  obtain ⟨lo, up⟩ := (Mix.exitBand.{u} α S P N B hm H hH (s / unitInterval.toNNReal α)).2.2 hα
  have ht : (α : ℝ) * ((s / unitInterval.toNNReal α : ℝ≥0) : ℝ) = s := by
    rw [NNReal.coe_div, unitInterval.coe_toNNReal, mul_div_cancel₀ _ hα.ne']
  rw [ht] at lo up
  rw [scaledCurve, e]
  constructor
  · rw [div_le_iff₀ hα] at lo
    linarith
  · rw [le_div_iff₀ (by positivity)] at up
    linarith

/-- Variances of flat scores converge along fractions with limit zero. -/
private lemma curve_limit {α : ℕ → unitInterval} (hα : Tendsto α atTop (𝓝 0)) {F : ℕ → ℝ≥0 → ℝ}
    (h : ∀ n, ScoreCurve.{u} (α n) (F n)) {U : ℝ≥0 → ℝ} (h' : ScoreCurve.{u} 0 U) (s : ℝ≥0) :
    Tendsto (fun n => F n s) atTop (𝓝 (U s)) := by
  choose S m P hP G hG k using h
  obtain ⟨S', m', Q, hQ, G', hG', k'⟩ := h'
  have l₁ := Mix.FractionZero.score_limit Mix.Frac.fractionLimits hα hG hG' s (F := fun x => x)
    continuous_id ⟨1, 1, fun x => by linarith⟩
  have l₂ := Mix.FractionZero.score_limit Mix.Frac.fractionLimits hα hG hG' s
    (F := fun x => x ^ 2) (by fun_prop) ⟨1, 2, fun x => by rw [abs_pow, one_mul]; gcongr; linarith⟩
  rw [(k' s).2, variance_eq_sub (k' s).1]
  refine (l₂.2.2.sub (l₁.2.2.pow 2)).congr fun n => ?_
  rw [(k n s).2]
  exact (variance_eq_sub (k n s).1).symm

/-- At every fixed time of the sticky clock the variance converges to the Brownian one. -/
private lemma clock_limit {V : unitInterval → ℝ≥0 → ℝ} {U : ℝ≥0 → ℝ}
    (hV : ∀ α : unitInterval, 0 < (α : ℝ) → IsPhysicalVariance.{u} α (V α))
    (hU : IsBrownianVariance.{u} U) (s : ℝ≥0) :
    Tendsto (fun α => scaledCurve α (V α) s) (𝓝[>] 0) (𝓝 (U s)) := by
  refine tendsto_of_seq_tendsto fun x hx => ?_
  obtain ⟨h0, hp⟩ := tendsto_nhdsWithin_iff.1 hx
  obtain ⟨k, hk⟩ := eventually_atTop.1 hp
  refine (tendsto_add_atTop_iff_nat k).1 ?_
  have pos (n : ℕ) : 0 < (x (n + k) : ℝ) := hk (n + k) (Nat.le_add_left k n)
  exact curve_limit ((tendsto_add_atTop_iff_nat k).2 h0)
    (fun n => physical_curve (pos n) (hV _ (pos n))) (brownian_curve hU).1 s

/-- **Piece a of T:exit-up.** -/
theorem clockTransfer : ClockTransfer.{u} := fun _ _ hV hU =>
  ⟨fun α hα => ⟨physical_band hα (hV α hα), physical_flat hα (hV α hα)⟩,
    (brownian_curve hU).2.1, (brownian_curve hU).2.2, clock_limit hV hU⟩

end TetrominoDeposition.Later.Crossover.Parts
