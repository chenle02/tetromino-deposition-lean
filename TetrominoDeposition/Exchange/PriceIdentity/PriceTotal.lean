/-
Le Chen. Integration in the price: if the density of a price b is the expected change of
(x - b)_+ from X to Y, its total mass is half the change of the second moment. The linear
terms cancel since X and Y have one mean.
-/

module
public import TetrominoDeposition.Exchange.PriceIdentity.PriceDCT
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Exchange.PriceIdentity

/-- The positive part, integrated over the prices in `[-h, h]`, with its two divergent terms removed. -/
def priceRem (h x : ℝ) : ℝ := (∫ b in Icc (-h) h, max (x - b) 0) - h ^ 2 / 2 - h * x

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}

lemma integrable_of_sq (hX : Measurable X) (h2 : Integrable (fun ω => X ω ^ 2) P) :
    Integrable X P :=
  ((memLp_two_iff_integrable_sq hX.aestronglyMeasurable).2 h2).integrable one_le_two

lemma priceRem_measurable {h : ℝ} (hh : 0 ≤ h) : Measurable (priceRem h) := by
  have : priceRem h = fun x => (1/2 : ℝ) * x ^ 2 - (1/2 : ℝ) * (max (|x| - h) 0) ^ 2 :=
    funext fun x => price_pos_part_Icc_eq_rem x h hh
  rw [this]
  fun_prop

omit [IsProbabilityMeasure P] in
lemma priceRem_integrable (hX : Measurable X) (h2 : Integrable (fun ω => X ω ^ 2) P)
    {h : ℝ} (hh : 0 ≤ h) : Integrable (fun ω => priceRem h (X ω)) P := by
  refine (h2.const_mul (1/2 : ℝ)).mono'
    ((priceRem_measurable hh).comp hX).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  have := price_rem_nonneg_le (X ω) h hh
  rw [Real.norm_eq_abs]
  exact abs_le.2 ⟨by unfold priceRem; nlinarith [this.1, sq_nonneg (X ω)], this.2⟩

lemma pos_diff_abs_le (x y b : ℝ) : |max (y - b) 0 - max (x - b) 0| ≤ |y - x| := by
  have := abs_max_sub_max_le_abs (y - b) (x - b) 0
  simpa using this

lemma pos_diff_prod (hX : Measurable X) (hY : Measurable Y)
    (hX2 : Integrable (fun ω => X ω ^ 2) P) (hY2 : Integrable (fun ω => Y ω ^ 2) P) (h : ℝ) :
    Integrable (fun p : ℝ × Ω => max (Y p.2 - p.1) 0 - max (X p.2 - p.1) 0)
      ((volume.restrict (Icc (-h) h)).prod P) := by
  have hd : Integrable (fun p : ℝ × Ω => Y p.2 - X p.2)
      ((volume.restrict (Icc (-h) h)).prod P) :=
    ((integrable_of_sq hY hY2).sub (integrable_of_sq hX hX2)).comp_snd _
  refine hd.mono (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun p => ?_)
  simpa only [Real.norm_eq_abs] using pos_diff_abs_le (X p.2) (Y p.2) p.1

/-- The prices in `[-h, h]`: the two square terms and the linear terms cancel. -/
lemma pos_diff_window (hX : Measurable X) (hY : Measurable Y)
    (hX2 : Integrable (fun ω => X ω ^ 2) P) (hY2 : Integrable (fun ω => Y ω ^ 2) P)
    (hm : ∫ ω, X ω ∂P = ∫ ω, Y ω ∂P) {h : ℝ} (hh : 0 ≤ h) :
    (∫ b in Icc (-h) h, ∫ ω, (max (Y ω - b) 0 - max (X ω - b) 0) ∂P) =
      (∫ ω, priceRem h (Y ω) ∂P) - ∫ ω, priceRem h (X ω) ∂P := by
  have hc (x : ℝ) : IntegrableOn (fun b => max (x - b) 0) (Icc (-h) h) :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_compact isCompact_Icc
  have hin (ω : Ω) : (∫ b in Icc (-h) h, (max (Y ω - b) 0 - max (X ω - b) 0)) =
      (priceRem h (Y ω) - priceRem h (X ω)) + h * (Y ω - X ω) := by
    rw [integral_sub (hc _) (hc _)]
    unfold priceRem
    ring
  have hXi := integrable_of_sq hX hX2
  have hYi := integrable_of_sq hY hY2
  have hrX := priceRem_integrable hX hX2 hh
  have hrY := priceRem_integrable hY hY2 hh
  rw [integral_integral_swap (pos_diff_prod hX hY hX2 hY2 h)]
  simp only [hin]
  have h1 : Integrable (fun ω => priceRem h (Y ω) - priceRem h (X ω)) P := hrY.sub hrX
  have h2 : Integrable (fun ω => h * (Y ω - X ω)) P := (hYi.sub hXi).const_mul h
  rw [integral_add h1 h2, integral_sub hrY hrX, integral_const_mul, integral_sub hYi hXi, hm]
  ring

/-- Total mass of the price density, and its sign. -/
theorem price_total (hX : Measurable X) (hY : Measurable Y)
    (hX2 : Integrable (fun ω => X ω ^ 2) P) (hY2 : Integrable (fun ω => Y ω ^ 2) P)
    (hm : ∫ ω, X ω ∂P = ∫ ω, Y ω ∂P) {Φ : ℝ → ℝ≥0∞}
    (hΦ : ∀ᵐ b : ℝ, 0 ≤ ∫ ω, (max (Y ω - b) 0 - max (X ω - b) 0) ∂P ∧
      Φ b = ENNReal.ofReal (∫ ω, (max (Y ω - b) 0 - max (X ω - b) 0) ∂P)) :
    0 ≤ (1/2 : ℝ) * ((∫ ω, Y ω ^ 2 ∂P) - ∫ ω, X ω ^ 2 ∂P) ∧
    ∫⁻ b, Φ b = ENNReal.ofReal
      ((1/2 : ℝ) * ((∫ ω, Y ω ^ 2 ∂P) - ∫ ω, X ω ^ 2 ∂P)) := by
  let J : ℝ → ℝ := fun b => ∫ ω, (max (Y ω - b) 0 - max (X ω - b) 0) ∂P
  have hwin (h : ℕ) : ∫⁻ b in Icc (-(h:ℝ)) h, Φ b = ENNReal.ofReal
      ((∫ ω, priceRem h (Y ω) ∂P) - ∫ ω, priceRem h (X ω) ∂P) := by
    have hJ : Integrable J (volume.restrict (Icc (-(h:ℝ)) h)) :=
      (pos_diff_prod hX hY hX2 hY2 h).integral_prod_left
    rw [← pos_diff_window hX hY hX2 hY2 hm (Nat.cast_nonneg h),
      ofReal_integral_eq_lintegral_ofReal hJ
        ((ae_restrict_of_ae hΦ).mono fun b hb => hb.1)]
    exact lintegral_congr_ae ((ae_restrict_of_ae hΦ).mono fun b hb => hb.2)
  have hmono : Monotone fun h : ℕ => Icc (-(h:ℝ)) (h:ℝ) := fun h k hk =>
    Icc_subset_Icc (neg_le_neg (Nat.cast_le.2 hk)) (Nat.cast_le.2 hk)
  have hU : (⋃ h : ℕ, Icc (-(h:ℝ)) (h:ℝ)) = univ := by
    refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    obtain ⟨k, hk⟩ := exists_nat_ge |x|
    exact ⟨k, abs_le.1 hk⟩
  have hsup : ∫⁻ b, Φ b = ⨆ h : ℕ, ∫⁻ b in Icc (-(h:ℝ)) h, Φ b := by
    rw [← setLIntegral_iUnion_of_directed Φ hmono.directed_le, hU, Measure.restrict_univ]
  have hl1 : Tendsto (fun h : ℕ => ∫⁻ b in Icc (-(h:ℝ)) h, Φ b) atTop (𝓝 (∫⁻ b, Φ b)) := by
    rw [hsup]
    exact tendsto_atTop_iSup fun h k hk => lintegral_mono_set (hmono hk)
  have hl2 : Tendsto (fun h : ℕ =>
      (∫ ω, priceRem h (Y ω) ∂P) - ∫ ω, priceRem h (X ω) ∂P) atTop
      (𝓝 ((1/2 : ℝ) * ((∫ ω, Y ω ^ 2 ∂P) - ∫ ω, X ω ^ 2 ∂P))) := by
    have h := (price_rem_expect_tendsto hY hY2).sub (price_rem_expect_tendsto hX hX2)
    rwa [integral_const_mul, integral_const_mul, ← mul_sub] at h
  refine ⟨ge_of_tendsto' hl2 fun h => ?_, ?_⟩
  · rw [← pos_diff_window hX hY hX2 hY2 hm (Nat.cast_nonneg h)]
    exact integral_nonneg_of_ae ((ae_restrict_of_ae hΦ).mono fun b hb => hb.1)
  · simp only [hwin] at hl1
    exact tendsto_nhds_unique hl1 (ENNReal.tendsto_ofReal hl2)

end TetrominoDeposition.Exchange.PriceIdentity
