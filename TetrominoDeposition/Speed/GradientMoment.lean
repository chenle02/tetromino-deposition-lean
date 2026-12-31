/-
Le Chen. Clause (a) of StationaryGradients (E:power-gradient):
E|w_t(0) - u| ≤ 4 g(u) + 2|u| at every age t. The moment f is subadditive
(GradientSubadd) and f ≤ ψ = 2d·rate − 2·drift + |u| (GainRate). The rate is the right
  derivative of the mean score, measurable as a limit of difference quotients and bounded, so
  the fundamental theorem gives ∫_0^t ψ ≤ t(2g + |u|) by the superadditive bound on the mean.
  Averaging f(t) ≤ ψ(r) + ψ(t-r) over r ∈ [0,t] gives the claim. (M2).
-/
module

public import TetrominoDeposition.Speed.GainRate
public import TetrominoDeposition.Cell.RealMeanBound

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace TetrominoDeposition.Speed

open Graphical Cell Ages

universe v

variable {Ω : Type v} [MeasurableSpace Ω] (X : Diagram Ω)

lemma rate_tendsto (u : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun n : ℕ => (1 / ((n:ℝ) + 1))⁻¹ *
      (meanAt X u (r + 1 / ((n:ℝ) + 1)) - meanAt X u r)) atTop (𝓝 (rateAt X u r)) := by
  have hd := meanAt_deriv X u hr
  rw [hasDerivWithinAt_iff_tendsto_slope] at hd
  have hseq : Tendsto (fun n : ℕ => r + 1 / ((n:ℝ) + 1)) atTop (𝓝[Ici r \ {r}] r) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall fun n => ?_⟩
    · have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add r
      simpa using this
    · have hp : (0:ℝ) < 1 / ((n:ℝ) + 1) := Nat.one_div_pos_of_nat
      refine ⟨?_, fun h => ?_⟩
      · simp only [mem_Ici]; linarith
      · rw [mem_singleton_iff] at h; linarith
  refine Tendsto.congr (fun n => ?_) (hd.comp hseq)
  simp only [Function.comp_apply, slope, vsub_eq_sub, smul_eq_mul, add_sub_cancel_left]

lemma rate_aesm (u t : ℝ) : AEStronglyMeasurable (rateAt X u) (volume.restrict (Ioc 0 t)) := by
  have hc := meanAt_continuousOn X u
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun (n : ℕ) r => (1 / ((n:ℝ) + 1))⁻¹ *
      (meanAt X u (r + 1 / ((n:ℝ) + 1)) - meanAt X u r)) (fun n => ?_) ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    have h1 : ContinuousOn (fun r => meanAt X u (r + 1 / ((n:ℝ) + 1))) (Ioc 0 t) :=
      hc.comp (continuousOn_id.add continuousOn_const) fun r hr => by
        have hp : (0:ℝ) < 1 / ((n:ℝ) + 1) := Nat.one_div_pos_of_nat
        simp only [mem_Ici, id]
        linarith [hr.1]
    have h2 : ContinuousOn (meanAt X u) (Ioc 0 t) := hc.mono fun r hr => le_of_lt hr.1
    exact continuousOn_const.mul (h1.sub h2)
  · exact ae_restrict_of_forall_mem measurableSet_Ioc fun r hr =>
      rate_tendsto X u (le_of_lt hr.1)

lemma rate_integrable (u : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (rateAt X u) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  have : IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) t)) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  refine Integrable.of_bound (rate_aesm X u t)
    (2 * (1 + 2 * (bondCost X.α + |u / X.d|)) / X.α) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => ?_
  obtain ⟨h0, h1⟩ := rateAt_bounds X u (le_of_lt hr.1)
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact h1

lemma rate_ftc (u : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ r in (0:ℝ)..t, rateAt X u r = meanAt X u t - meanAt X u 0 :=
  intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
    ((meanAt_continuousOn X u).mono Icc_subset_Ici_self)
    (fun r hr => (meanAt_deriv X u (le_of_lt hr.1)).mono Ioi_subset_Ici_self)
    (rate_integrable X u ht)

/-- The sticky mean score in terms of the physical mean. -/
lemma mean_eq (u r : ℝ) : X.mean r u = X.d * meanAt X u r - X.drift * r := by
  have hi := lineScore_integrable X 0 (initialWindow (X.physical r)) (u / X.d)
  unfold Diagram.mean Diagram.score
  rw [slab_zero_eq, integral_sub (hi.const_mul _) (integrable_const _), integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul]
  rfl

lemma meanAt_nonneg (u r : ℝ) : 0 ≤ meanAt X u r :=
  ((scoreLaws.{v}.2.2 (cellLaw X.α) Ω X.law X.N (marks ∘ X.B) (cell_inputs X.clocks)).2 0
    (initialWindow (X.physical r)) .output (u / X.d)).2.1

/-- The superadditive bound: the mean is at most the speed times the age. -/
lemma mean_le (u : ℝ) {r : ℝ} (hr : 0 ≤ r) : X.mean r u ≤ r * X.speed u := by
  have hd0 : 0 < X.d := Real.sqrt_pos.2 X.pos
  have hb := mean_below_speed (cell_inputs X.clocks) .output (u / X.d) 0 (X.physical r)
  have hm : meanAt X u r = ∫ ω, scoreFromZero X.N (marks ∘ X.B) .output (u / X.d) 0
      (X.physical r) ω ∂X.law := rfl
  have hp : (X.physical r : ℝ) = r / X.α := Real.coe_toNNReal _ (div_nonneg hr X.pos.le)
  have hα : (X.α : ℝ) = X.d * X.d := (Real.mul_self_sqrt X.pos.le).symm
  rw [← hm, hp] at hb
  rw [mean_eq]
  unfold Diagram.speed
  have hv : X.d * meanAt X u r ≤ r * (velocity X.law X.N (marks ∘ X.B) (u / X.d) / X.d) := by
    calc X.d * meanAt X u r
        ≤ X.d * (velocity X.law X.N (marks ∘ X.B) (u / X.d) * (r / X.α)) :=
          mul_le_mul_of_nonneg_left hb hd0.le
      _ = r * (velocity X.law X.N (marks ∘ X.B) (u / X.d) / X.d) := by
          rw [hα]; field_simp
  linarith

/-- The averaged bound ψ. -/
def psiAt (u r : ℝ) : ℝ := 2 * X.d * rateAt X u r + (|u| - 2 * X.drift)

lemma psi_integrable (u : ℝ) {t : ℝ} (ht : 0 ≤ t) : IntervalIntegrable (psiAt X u) volume 0 t :=
  ((rate_integrable X u ht).const_mul (2 * X.d)).add intervalIntegrable_const

lemma psi_bound (u : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ r in (0:ℝ)..t, psiAt X u r ≤ t * (2 * X.speed u + |u|) := by
  have hd0 : 0 < X.d := Real.sqrt_pos.2 X.pos
  have hi := rate_integrable X u ht
  unfold psiAt
  rw [intervalIntegral.integral_add (hi.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, rate_ftc X u ht, intervalIntegral.integral_const,
    smul_eq_mul, sub_zero]
  have h1 := mean_le X u ht
  have h3 : 0 ≤ X.d * meanAt X u 0 := mul_nonneg hd0.le (meanAt_nonneg X u 0)
  rw [mean_eq] at h1
  linarith

lemma moment_le_psi (u : ℝ) {r : ℝ} (hr : 0 ≤ r) : momentAt X u r ≤ psiAt X u r := by
  have h1 := gradient_abs_le X u hr
  have gi := gradient_integrable X 0 r u 0
  have h2 : momentAt X u r ≤ ∫ ω, |X.gradient 0 r u 0 ω| ∂X.law + |u| := by
    unfold momentAt
    calc ∫ ω, |X.gradient 0 r u 0 ω - u| ∂X.law
        ≤ ∫ ω, (|X.gradient 0 r u 0 ω| + |u|) ∂X.law :=
          integral_mono (gi.sub (integrable_const u)).abs (gi.abs.add (integrable_const _))
            fun ω => abs_sub _ _
      _ = ∫ ω, |X.gradient 0 r u 0 ω| ∂X.law + |u| := by
          rw [integral_add gi.abs (integrable_const _)]
          simp
  unfold psiAt
  linarith

/-- Clause (a): the gradient moment bound at every age. -/
theorem gradientMoment.{w} : GradientMoment.{w} := by
  intro Ω _ X u t ht
  refine ⟨gradient_integrable X _ _ _ _, ?_⟩
  have pos : ∀ s : ℝ, 0 < s → momentAt X u s ≤ 4 * X.speed u + 2 * |u| := fun s hs => by
    have hψ := psi_integrable X u hs.le
    have hψ' : IntervalIntegrable (fun r => psiAt X u (s - r)) volume 0 s := by
      simpa using (hψ.comp_sub_left s).symm
    have key : ∫ _ in (0:ℝ)..s, momentAt X u s ≤
        ∫ r in (0:ℝ)..s, (psiAt X u r + psiAt X u (s - r)) := by
      refine intervalIntegral.integral_mono_on hs.le intervalIntegrable_const (hψ.add hψ')
        fun r hr => ?_
      have h := moment_subadd X u hr.1 (sub_nonneg.mpr hr.2)
      rw [add_sub_cancel] at h
      linarith [moment_le_psi X u hr.1, moment_le_psi X u (sub_nonneg.mpr hr.2)]
    rw [intervalIntegral.integral_const, intervalIntegral.integral_add hψ hψ',
      intervalIntegral.integral_comp_sub_left (fun r => psiAt X u r)] at key
    simp only [sub_zero, sub_self, smul_eq_mul] at key
    have hb := psi_bound X u hs.le
    have : s * momentAt X u s ≤ s * (4 * X.speed u + 2 * |u|) := by linarith
    exact le_of_mul_le_mul_left this hs
  show momentAt X u t ≤ _
  rcases ht.lt_or_eq with htp | rfl
  · exact pos t htp
  · have h1 := pos 1 one_pos
    have := momentAt_nonneg X u 1
    rw [moment_zero]
    linarith

end TetrominoDeposition.Speed
