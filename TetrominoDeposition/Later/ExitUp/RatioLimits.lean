/-
Le Chen. The variance ratios are continuous through zero and converge uniformly on
compact intervals of the sticky clock, and the downward exit is at least z on that clock.
Book, Chapter 12.
-/
module

public import TetrominoDeposition.Later.ExitUp.SplitTarget
public import TetrominoDeposition.Mix.Frac.Noise

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Later.Crossover

open Graphical (Counts Time)

namespace RatioLimits

open Parts (scaledCurve varianceEnvelopes)

/-! ### One curve -/

/-- The increments up to the time T are at most C times the length. -/
def LipUpTo (F : Time → ℝ) (T : Time) (C : ℝ) : Prop :=
  ∀ s t : Time, s ≤ t → t ≤ T → |F t - F s| ≤ C * ((t : ℝ) - s)

lemma LipUpTo.dist {F : Time → ℝ} {T : Time} {C : ℝ} (h : LipUpTo F T C) {s t : Time}
    (hs : s ≤ T) (ht : t ≤ T) : |F t - F s| ≤ C * |(t : ℝ) - s| := by
  rcases le_total s t with e | e
  · rw [abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 e))]
    exact h s t e ht
  · rw [abs_sub_comm, abs_sub_comm (t : ℝ), abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 e))]
    exact h t s e hs

lemma ratio_pos (F : Time → ℝ) {s : Time} (hs : s ≠ 0) : varianceRatio F s = F s / s := by
  simp [varianceRatio, hs]

/-- Near zero the two exponential bounds hold the ratio within 2s of one. -/
lemma ratio_near {F : Time → ℝ} (h : varianceEnvelopes F) {s : Time} (hs : (s : ℝ) ≤ 1 / 2) :
    |varianceRatio F s - 1| ≤ 2 * s := by
  rcases eq_or_ne s 0 with rfl | h0
  · simp [varianceRatio]
  have s0 : (0 : ℝ) < s := NNReal.coe_pos.2 (pos_iff_ne_zero.2 h0)
  obtain ⟨lo, up⟩ := h s
  have b1 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := -(s : ℝ))
    (by rw [abs_neg, abs_of_pos s0]; linarith))).2
  have b2 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := 2 * (s : ℝ))
    (by rw [abs_of_pos (by linarith)]; linarith))).2
  have e : varianceRatio F s - 1 = (F s - s) / s := by
    rw [ratio_pos F h0, sub_div, div_self s0.ne']
  rw [e, abs_div, abs_of_pos s0, div_le_iff₀ s0, abs_le]
  constructor <;> nlinarith [sq_nonneg (s : ℝ)]

/-- The ratio is continuous, at zero as well. -/
lemma ratio_continuous {F : Time → ℝ} (h : varianceEnvelopes F)
    (hL : ∀ T, ∃ C : ℝ, 0 < C ∧ LipUpTo F T C) : Continuous (varianceRatio F) := by
  have cF : Continuous F := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    obtain ⟨C, -, hC⟩ := hL (x + 1)
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (g := fun y : Time =>
      C * |(y : ℝ) - x|) (Eventually.of_forall fun _ => dist_nonneg) ?_ ?_)
    · filter_upwards [Iio_mem_nhds (lt_add_one x)] with y hy
      exact hC.dist (le_add_of_nonneg_right zero_le_one) (le_of_lt hy)
    · have : Continuous fun y : Time => C * |(y : ℝ) - x| := by fun_prop
      simpa using this.tendsto x
  refine continuous_iff_continuousAt.2 fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (g := fun y : Time => 2 * (y : ℝ))
      (Eventually.of_forall fun _ => dist_nonneg) ?_ ?_)
    · have : (0 : Time) < 1 / 2 := by positivity
      filter_upwards [Iio_mem_nhds this] with y hy
      have hy' : (y : ℝ) ≤ 1 / 2 := by exact_mod_cast (le_of_lt hy)
      have := ratio_near h hy'
      rwa [Real.dist_eq, show varianceRatio F 0 = 1 by simp [varianceRatio]]
    · have : Continuous fun y : Time => 2 * (y : ℝ) := by fun_prop
      simpa using this.tendsto 0
  · have q : ContinuousAt (fun y : Time => F y / (y : ℝ)) x :=
      cF.continuousAt.div NNReal.continuous_coe.continuousAt (NNReal.coe_ne_zero.2 hx)
    refine q.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact (ratio_pos F hy).symm

/-! ### Uniform convergence -/

/-- Pointwise convergence is uniform on [0,T] for the ratios, given the two exponential bounds
and one constant for the increments. -/
lemma ratio_uniform {ι : Type*} {l : Filter ι} {G : ι → Time → ℝ} {U : Time → ℝ} {T : Time}
    {C : ℝ} (hC : 0 < C) (hU : varianceEnvelopes U) (lU : LipUpTo U T C)
    (hG : ∀ᶠ i in l, varianceEnvelopes (G i) ∧ LipUpTo (G i) T C)
    (lim : ∀ s, Tendsto (fun i => G i s) l (𝓝 (U s))) :
    TendstoUniformlyOn (fun i => varianceRatio (G i)) (varianceRatio U) l (Icc 0 T) := by
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc,
    Metric.tendstoLocallyUniformlyOn_iff]
  intro η hη x hx
  rcases eq_or_ne x 0 with rfl | h0
  · let δ : Time := min (1 / 2) (η / 8).toNNReal
    have hδ : 0 < δ := lt_min (by positivity) (Real.toNNReal_pos.2 (by positivity))
    refine ⟨Iio δ, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ), ?_⟩
    filter_upwards [hG] with i hi y hy
    have y1 : (y : ℝ) ≤ 1 / 2 := by exact_mod_cast (le_of_lt hy).trans (min_le_left _ _)
    have y2 : (y : ℝ) ≤ η / 8 := by
      have := NNReal.coe_le_coe.2 ((le_of_lt hy).trans (min_le_right _ _))
      rwa [Real.coe_toNNReal _ (by positivity)] at this
    have a := abs_le.1 (ratio_near hU y1)
    have b := abs_le.1 (ratio_near hi.1 y1)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [a.1, a.2, b.1, b.2]
  · have x0 : (0 : ℝ) < x := NNReal.coe_pos.2 (pos_iff_ne_zero.2 h0)
    let e : ℝ := min (x / 2) (η * x / (8 * C))
    have he : 0 < e := lt_min (by positivity) (by positivity)
    refine ⟨Metric.ball x e ∩ Icc 0 T, inter_mem (mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds x he)) self_mem_nhdsWithin, ?_⟩
    have near := (Metric.tendsto_nhds.1 (lim x)) (η * x / 8) (by positivity)
    filter_upwards [hG, near] with i hi hn y hy
    have hd : |(y : ℝ) - x| < e := by simpa [NNReal.dist_eq] using hy.1
    have d1 := hd.trans_le (min_le_left _ _)
    have d2 : C * |(y : ℝ) - x| ≤ η * x / 8 := by
      have := mul_le_mul_of_nonneg_left (hd.trans_le (min_le_right _ _)).le hC.le
      refine this.trans (le_of_eq ?_)
      field_simp
    have y0 : (x : ℝ) / 2 < y := by linarith [(abs_lt.1 d1).1]
    have y0' : (0 : ℝ) < y := by linarith
    have hy0 : y ≠ 0 := NNReal.coe_ne_zero.1 y0'.ne'
    have a := abs_le.1 ((lU.dist hx.2 hy.2.2).trans d2)
    have b := abs_le.1 ((hi.2.dist hx.2 hy.2.2).trans d2)
    rw [Real.dist_eq] at hn
    have c := abs_lt.1 hn
    rw [Real.dist_eq, ratio_pos _ hy0, ratio_pos _ hy0, ← sub_div, abs_div, abs_of_pos y0',
      div_lt_iff₀ y0']
    have m : η * (x / 2) < η * y := mul_lt_mul_of_pos_left y0 hη
    have m0 : 0 < η * x := mul_pos hη x0
    rw [abs_lt]
    constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]

/-! ### Change of clock -/

/-- The ratio of the curve on the sticky clock is the ratio of the physical curve. -/
lemma scaled_ratio {α : unitInterval} (hα : 0 < (α : ℝ)) (V : Time → ℝ) (t : Time) :
    varianceRatio (scaledCurve α V) (unitInterval.toNNReal α * t) = varianceRatio V t := by
  have a0 : unitInterval.toNNReal α ≠ 0 := fun h => hα.ne' (by
    rw [← unitInterval.coe_toNNReal, h, NNReal.coe_zero])
  rcases eq_or_ne t 0 with rfl | ht
  · simp [varianceRatio]
  rw [ratio_pos _ (mul_ne_zero a0 ht), ratio_pos _ ht, scaledCurve, mul_div_cancel_left₀ _ a0,
    NNReal.coe_mul, unitInterval.coe_toNNReal, mul_div_mul_left _ _ hα.ne']

lemma scaled_ratio' {α : unitInterval} (hα : 0 < (α : ℝ)) (V : Time → ℝ) (s : Time) :
    varianceRatio V (s / unitInterval.toNNReal α) = varianceRatio (scaledCurve α V) s := by
  have a0 : unitInterval.toNNReal α ≠ 0 := fun h => hα.ne' (by
    rw [← unitInterval.coe_toNNReal, h, NNReal.coe_zero])
  rw [← scaled_ratio hα, mul_div_cancel₀ _ a0]

/-! ### The lower barrier -/

/-- The lower bound for the ratio. -/
def floorRatio (y : ℝ) : ℝ := (1 - Real.exp (-y)) / y

lemma floor_anti {x y : ℝ} (hx : 0 < x) (hxy : x < y) : floorRatio y < floorRatio x := by
  have := strictConvexOn_exp.secant_strict_mono (a := 0) (x := -y) (y := -x) (mem_univ _)
    (mem_univ _) (mem_univ _) (by linarith) (by linarith) (by linarith)
  have e (u : ℝ) : (Real.exp (-u) - Real.exp 0) / (-u - 0) = floorRatio u := by
    rw [floorRatio, Real.exp_zero, sub_zero, ← neg_sub, neg_div_neg_eq]
  rwa [e, e] at this

lemma floor_root {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) : ∃ z, 0 < z ∧ floorRatio z = 1 - ε := by
  have d : 0 < 1 - ε := by linarith
  have le : ε ≤ (1 - ε)⁻¹ := h1.le.trans ((one_le_inv₀ d).2 (by linarith))
  have c : ContinuousOn floorRatio (Icc ε (1 - ε)⁻¹) := by
    unfold floorRatio
    exact ContinuousOn.div (by fun_prop) continuousOn_id fun y hy => (h0.trans_le hy.1).ne'
  have up : 1 - ε ≤ floorRatio ε := by
    have b := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := -ε)
      (by rw [abs_neg, abs_of_pos h0]; exact h1.le))).2
    rw [floorRatio, le_div_iff₀ h0]
    nlinarith
  have lo : floorRatio (1 - ε)⁻¹ ≤ 1 - ε := by
    rw [floorRatio, div_inv_eq_mul]
    have := Real.exp_pos (-(1 - ε)⁻¹)
    nlinarith
  obtain ⟨z, hz, e⟩ := intermediate_value_Icc' le c ⟨lo, up⟩
  exact ⟨z, h0.trans_le hz.1, e⟩

lemma barrier {α : unitInterval} (hα : 0 < (α : ℝ)) {V : Time → ℝ}
    (h : varianceEnvelopes (scaledCurve α V)) {ε z : ℝ}
    (ez : floorRatio z = 1 - ε) :
    ENNReal.ofReal z ≤ ENNReal.ofReal (α : ℝ) * lowerExit V ε := by
  have a0 : ENNReal.ofReal (α : ℝ) ≠ 0 := (ENNReal.ofReal_pos.2 hα).ne'
  rw [← ENNReal.div_le_iff' a0 ENNReal.ofReal_ne_top]
  refine le_sInf ?_
  rintro _ ⟨t, ⟨ht, hr⟩, rfl⟩
  change _ ≤ (t : ℝ≥0∞)
  rw [ENNReal.div_le_iff' a0 ENNReal.ofReal_ne_top, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul hα.le]
  refine ENNReal.ofReal_le_ofReal (not_lt.1 fun lt => ?_)
  have t0 : (0 : ℝ) < (α : ℝ) * t := mul_pos hα (NNReal.coe_pos.2 ht)
  have e : ((unitInterval.toNNReal α * t : Time) : ℝ) = (α : ℝ) * t := by
    rw [NNReal.coe_mul, unitInterval.coe_toNNReal]
  have n0 : unitInterval.toNNReal α * t ≠ 0 := NNReal.coe_ne_zero.1 (by rw [e]; exact t0.ne')
  have low := div_le_div_of_nonneg_right (h (unitInterval.toNNReal α * t)).1
    (NNReal.coe_nonneg (unitInterval.toNNReal α * t))
  rw [← ratio_pos _ n0, scaled_ratio hα, e] at low
  have := floor_anti t0 lt
  rw [ez] at this
  exact absurd (this.trans_le low) (not_lt.2 hr)

end RatioLimits

open RatioLimits in
/-- **X2c.** Compact convergence through zero and the lower barrier. -/
theorem ratiosFromMoments.{u} : Parts.RatiosFromMoments.{u} := by
  intro hM V U hD
  obtain ⟨hV, eU, ⟨Ω, _, P, _, N, W, hB, hU⟩, lim⟩ := hD
  subst hU
  have lU (T : Time) (C : ℝ) (hC : ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (W : Ω → Mix.Noise), Mix.CentredNoise (1 - r ^ 2) P N W →
        LipUpTo (Parts.flatVariance r P N W) T C) :
      LipUpTo (Parts.flatVariance 0 P N W) T C ∧ ∀ α : unitInterval, 0 < (α : ℝ) →
        LipUpTo (Parts.scaledCurve α (V α)) T C := by
    refine ⟨hC 0 le_rfl zero_le_one Ω P N W ?_, fun α hα => ?_⟩
    · have := (Mix.Frac.brownian_mix hB).toCentredNoise
      simpa using this
    · obtain ⟨-, Ω', _, P', _, N', W', hc, e⟩ := hV α hα
      rw [e]
      exact hC _ (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 α.2.2) Ω' P' N' W' hc
  have lip (T : Time) : ∃ C : ℝ, 0 < C ∧ LipUpTo (Parts.flatVariance 0 P N W) T C ∧
      ∀ α : unitInterval, 0 < (α : ℝ) → LipUpTo (Parts.scaledCurve α (V α)) T C := by
    obtain ⟨C, C0, hC⟩ := hM T
    exact ⟨C, C0, lU T C fun r r0 r1 Ω _ P _ N W hc s t hst htT =>
      (hC r r0 r1 Ω P N W hc s t hst htT).2.2⟩
  have pos : ∀ᶠ α : unitInterval in 𝓝[>] 0, 0 < (α : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with α hα
    exact hα
  refine ⟨ratio_continuous eU fun T => ?_, fun α hα => ?_, fun T => ?_, fun ε h0 h1 => ?_⟩
  · obtain ⟨C, C0, h, -⟩ := lip T
    exact ⟨C, C0, h⟩
  · have c := ratio_continuous (hV α hα).1 fun T => by
      obtain ⟨C, C0, -, h⟩ := lip T
      exact ⟨C, C0, h α hα⟩
    have := c.comp (continuous_const_mul (unitInterval.toNNReal α))
    exact this.congr fun t => scaled_ratio hα (V α) t
  · obtain ⟨C, C0, h, h'⟩ := lip T
    have := ratio_uniform (T := T) C0 eU h
      (pos.mono fun α hα => ⟨(hV α hα).1, h' α hα⟩) lim
    refine this.congr ?_
    filter_upwards [pos] with α hα s _
    exact (scaled_ratio' hα (V α) s).symm
  · obtain ⟨z, z0, ez⟩ := floor_root h0 h1
    refine ⟨z, z0, ez, fun y y0 ey => ?_, fun α hα => barrier hα (hV α hα).1 ez⟩
    change floorRatio y = 1 - ε at ey
    rcases lt_trichotomy y z with lt | eq | lt
    · linarith [floor_anti y0 lt]
    · exact eq
    · linarith [floor_anti z0 lt]

end TetrominoDeposition.Later.Crossover
