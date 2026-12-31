/-
Le Chen. Site redraw proof, one level of the probability step with a weight: the product bound
for one redraw, for a function of the clocks in place of an event. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.ReplayChance

@[expose] public section
noncomputable section

open Function Set MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open SpatialTest BoxRedraw

open scoped Classical ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {S : Set ℤ} {a r : Time}

/-- The redrawn field has the law of the field, for integrals. -/
lemma redraw_lintegral (h : MarkedClocks α μ N M) (S : Set ℤ) (har : a ≤ r)
    {g : ClockField → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ w, g (redraw S a r (clocksOf N M w.1) (clocksOf N M w.2)) ∂(μ.prod μ) =
      ∫⁻ w, g (clocksOf N M w) ∂μ := by
  have m := clocks_meas h
  have mR : Measurable fun w : Ω × Ω => redraw S a r (clocksOf N M w.1) (clocksOf N M w.2) :=
    (redraw_meas S a r).comp ((m.comp measurable_fst).prodMk (m.comp measurable_snd))
  rw [← lintegral_map hg mR, redraw_law h S har, lintegral_map hg m]

/-- One level of the redraw with weights. Φ is the failure recorded at the box, Q the
requirements of the redraw, among them that the chance of D after it is at most one
half. If on Q the old weight f is at most the new weight g after a redraw outside D,
then the integral of f over Φ and Q is at most twice the chance of Φ times that of g. -/
theorem level_weight (h : MarkedClocks α μ N M) (har : a ≤ r) {Φ Q D : Set ClockField}
    {f g : ClockField → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hQ : MeasurableSet Q) (hD : MeasurableSet D) (hΦ : IsLocal (strip S a r) Φ)
    (half : ∀ x ∈ Q, redrawChance μ N M S a r D x ≤ 1/2)
    (step : ∀ᵐ w ∂(μ.prod μ), clocksOf N M w.1 ∈ Q →
      redraw S a r (clocksOf N M w.1) (clocksOf N M w.2) ∉ D →
      f (clocksOf N M w.1) ≤ g (redraw S a r (clocksOf N M w.1) (clocksOf N M w.2))) :
    ∫⁻ w, (Φ ∩ Q).indicator f (clocksOf N M w) ∂μ ≤
      2 * (μ {w | clocksOf N M w ∈ Φ} * ∫⁻ w, g (clocksOf N M w) ∂μ) := by
  have m := clocks_meas h
  have hΦ' := IsLocal.measurableSet hΦ
  let R : Ω × Ω → ClockField := fun w => redraw S a r (clocksOf N M w.1) (clocksOf N M w.2)
  have mR : Measurable R :=
    (redraw_meas S a r).comp ((m.comp measurable_fst).prodMk (m.comp measurable_snd))
  let k : ClockField → ℝ≥0∞ := (Φ ∩ Q).indicator f
  have hk : Measurable k := hf.indicator (hΦ'.inter hQ)
  let F : Ω × Ω → ℝ≥0∞ := fun w => k (clocksOf N M w.1) * (R ⁻¹' Dᶜ).indicator 1 w
  have hF : Measurable F := (hk.comp (m.comp measurable_fst)).mul
    (measurable_one.indicator (mR hD.compl))
  -- the redraw succeeds with chance at least one half
  have c₁ : (1/2 : ℝ≥0∞) * ∫⁻ w, k (clocksOf N M w) ∂μ ≤ ∫⁻ w, F w ∂(μ.prod μ) := by
    have hk' : Measurable fun w => k (clocksOf N M w) := hk.comp m
    rw [lintegral_prod _ hF.aemeasurable, ← lintegral_const_mul _ hk']
    refine lintegral_mono fun w => ?_
    have ms : MeasurableSet {w' | redraw S a r (clocksOf N M w) (clocksOf N M w') ∈ D} :=
      ((redraw_pair_meas h S a r).comp (measurable_const.prodMk measurable_id)) hD
    have e : ∫⁻ w', F (w,w') ∂μ = k (clocksOf N M w) *
        μ {w' | redraw S a r (clocksOf N M w) (clocksOf N M w') ∈ D}ᶜ := by
      have e' : (fun w' => F (w,w')) = fun w' => k (clocksOf N M w) *
          ({w' | redraw S a r (clocksOf N M w) (clocksOf N M w') ∈ D}ᶜ).indicator 1 w' := rfl
      rw [e', lintegral_const_mul _ (measurable_one.indicator ms.compl),
        lintegral_indicator_one ms.compl]
    rw [e, mul_comm]
    by_cases hw : clocksOf N M w ∈ Φ ∩ Q
    · refine mul_le_mul_right ?_ _
      rw [measure_compl ms (measure_ne_top _ _), measure_univ,
        ← ENNReal.sub_half ENNReal.one_ne_top]
      exact tsub_le_tsub_left (half _ hw.2) 1
    · simp only [k, indicator_of_notMem hw, zero_mul, le_refl]
  -- on success the new weight is at least the old one
  have c₂ : ∫⁻ w, F w ∂(μ.prod μ) ≤
      ∫⁻ w, Φ.indicator 1 (clocksOf N M w.1) * g (R w) ∂(μ.prod μ) := by
    refine lintegral_mono_ae ?_
    filter_upwards [step] with w hw
    by_cases h₁ : clocksOf N M w.1 ∈ Φ ∩ Q
    · by_cases h₂ : R w ∈ D
      · have : w ∉ R ⁻¹' Dᶜ := fun h' => h' h₂
        simp only [F, indicator_of_notMem this, mul_zero, zero_le]
      · have h₃ : w ∈ R ⁻¹' Dᶜ := h₂
        simp only [F, k, indicator_of_mem h₁, indicator_of_mem h₃, indicator_of_mem h₁.1,
          Pi.one_apply, mul_one, one_mul]
        exact hw h₁.2 h₂
    · simp only [F, k, indicator_of_notMem h₁, zero_mul, zero_le]
  -- the failure reads only the old box
  have c₃ : ∫⁻ w, Φ.indicator 1 (clocksOf N M w.1) * g (R w) ∂(μ.prod μ) =
      μ {w | clocksOf N M w ∈ Φ} * ∫⁻ w, g (clocksOf N M w) ∂μ := by
    obtain ⟨D₀,hD₀,rfl⟩ := hΦ
    have hi : Measurable (D₀.indicator (1 : (Observation → ℕ) → ℝ≥0∞)) :=
      measurable_one.indicator hD₀
    have ind := (redraw_indep h S a r).comp hi hg
    have mo : Measurable fun w : Ω × Ω => region (strip S a r) (clocksOf N M w.1) :=
      (region_meas _).comp (m.comp measurable_fst)
    have e := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (hi.comp mo) (hg.comp mR) ind
    have e₁ : ∫⁻ w : Ω × Ω, D₀.indicator 1 (region (strip S a r) (clocksOf N M w.1)) ∂(μ.prod μ) =
        μ {w | clocksOf N M w ∈ region (strip S a r) ⁻¹' D₀} := by
      have hi' : Measurable fun w : Ω × Ω =>
          D₀.indicator (1 : (Observation → ℕ) → ℝ≥0∞) (region (strip S a r) (clocksOf N M w.1)) :=
        hi.comp mo
      rw [lintegral_prod _ hi'.aemeasurable]
      simp only [lintegral_const, measure_univ, mul_one]
      exact lintegral_indicator_one ((region_meas _).comp m hD₀)
    rw [← e₁, ← redraw_lintegral h S har hg]
    exact e
  have two : (2:ℝ≥0∞) * (1/2) = 1 := by
    rw [one_div]; exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  calc ∫⁻ w, k (clocksOf N M w) ∂μ
      = 2 * ((1/2) * ∫⁻ w, k (clocksOf N M w) ∂μ) := by rw [← mul_assoc, two, one_mul]
    _ ≤ 2 * ∫⁻ w, F w ∂(μ.prod μ) := by gcongr
    _ ≤ 2 * ∫⁻ w, Φ.indicator 1 (clocksOf N M w.1) * g (R w) ∂(μ.prod μ) := by gcongr
    _ = _ := by rw [c₃]

end Competition

end TetrominoDeposition.Cell
