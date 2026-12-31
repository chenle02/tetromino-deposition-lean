/-
Le Chen. T:sh-order, I4b, following SQ1 Q5d part (a). Continuity of t ↦ L_t
(MadContinuous), hence Hits of Sh/UprightSecants/Decay/PartsTarget.lean. Book, Chapter 20:
finite search (MadPath), no fixed atoms (no_ring_ae), domination by the score at a later age.
Adapted from Sh/Decay/Mad.lean for the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightSecants.Decay.Hits
public import TetrominoDeposition.Sh.UprightSecants.Decay.MadPath
public import TetrominoDeposition.Graphical.Depth
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.UprightSecants.Decay

open Graphical

universe u

/-- A Poisson count is positive with chance 1 - e^(-r) ≤ r. -/
lemma poisson_pos_le (r : ℝ≥0) : (poissonMeasure r) {k : ℕ | 1 ≤ k} ≤ (r : ℝ≥0∞) := by
  have e : {k : ℕ | 1 ≤ k} = {0}ᶜ := by ext k; simp [Nat.one_le_iff_ne_zero]
  rw [e, ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
    probReal_compl_eq_one_sub (measurableSet_singleton 0), poissonMeasure_real_singleton]
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
  rw [← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  have := Real.add_one_le_exp (-(r : ℝ))
  linarith

/-- No fixed atoms: the anchor clock rings at a fixed positive time with chance zero. -/
lemma no_ring_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Counts}
    (hN : Clocks P N) {t : Time} (ht : 0 < t) : ∀ᵐ ω ∂P, ¬ ring (N ω) 0 t := by
  rw [ae_iff]
  simp only [not_not]
  set A := {ω | ring (N ω) 0 t}
  have key (ε : ℝ≥0) (hε : 0 < ε) (hεt : ε ≤ t) : P A ≤ ε := by
    have hAB : A ≤ᵐ[P] (fun ω => N ω 0 t - N ω 0 (t - ε)) ⁻¹' {k : ℕ | 1 ≤ k} := by
      filter_upwards [hN.2.1] with ω hω hA
      have h1 : N ω 0 (t - ε) ≤ Function.leftLim (N ω 0) t :=
        (hω 0).2.1.le_leftLim (tsub_lt_self ht hε)
      have h2 := hA.2
      change 1 ≤ N ω 0 t - N ω 0 (t - ε)
      omega
    have hlaw := hN.2.2.2.2 0 (t - ε) t tsub_le_self
    rw [tsub_tsub_cancel_of_le hεt] at hlaw
    refine (measure_mono_ae hAB).trans ?_
    rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable (MeasurableSet.of_discrete),
      hlaw.map_eq]
    exact poisson_pos_le ε
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
  rw [zero_add]
  exact (key (min ε t) (lt_min hε ht) (min_le_right _ _)).trans
    (ENNReal.coe_le_coe.mpr (min_le_left _ _))

/-- **Continuity of the flat deviation.** -/
theorem madContinuous : MadContinuous.{u} := by
  intro hin Ω _ P _ N hN t ht
  apply ContinuousAt.continuousWithinAt
  have ht0 : (0 : Time) < t := lt_of_lt_of_le zero_lt_one ht
  obtain ⟨g, hg⟩ := UprightScales.speed_laws hin.1
  have hint (s : Time) : Integrable (fun ω => Upright.field N s 0 0 ω) P :=
    (hg Ω P N hN).2.1 s 0 0
  have hgood := (depth_and_good hN).2
  have hcont : ∀ᵐ ω ∂P, ContinuousAt (fun s => Upright.field N s 0 0 ω) t := by
    filter_upwards [hgood, no_ring_ae hN ht0] with ω hω hr
    have e : (fun s => Upright.field N s 0 0 ω) = height (N ω) :=
      funext fun s => anchor_height hω s
    rw [e]
    exact height_continuousAt hω ht0 hr
  have hnb : ∀ᶠ s in 𝓝 t, s ≤ t + 1 :=
    Filter.eventually_of_mem (Iio_mem_nhds (lt_add_one t)) fun _ hs => le_of_lt hs
  have hbd : ∀ᶠ s in 𝓝 t, ∀ᵐ ω ∂P, ‖Upright.field N s 0 0 ω‖ ≤ Upright.field N (t + 1) 0 0 ω :=
    hnb.mono fun s hs => by
      filter_upwards [hgood] with ω hω
      rw [anchor_height hω, anchor_height hω, Real.norm_of_nonneg (height_nonneg hω s)]
      exact height_mono hω hs
  have hm : ContinuousAt (fun s => Upright.Growth.mean P N s 0) t :=
    continuousAt_of_dominated (Eventually.of_forall fun s => (hint s).aestronglyMeasurable)
      hbd (hint (t + 1)) hcont
  have hm_le (s : Time) (hs : s ≤ t + 1) : Upright.Growth.mean P N s 0 ≤ Upright.Growth.mean P N (t + 1) 0 :=
    integral_mono_ae (hint s) (hint _) (hgood.mono fun ω hω => by
      rw [anchor_height hω, anchor_height hω]
      exact height_mono hω hs)
  have hm_nonneg (s : Time) : 0 ≤ Upright.Growth.mean P N s 0 :=
    integral_nonneg_of_ae (hgood.mono fun ω hω => by
      rw [Pi.zero_apply, anchor_height hω]
      exact height_nonneg hω s)
  refine continuousAt_of_dominated
    (bound := fun ω => Upright.field N (t + 1) 0 0 ω + Upright.Growth.mean P N (t + 1) 0)
    (Eventually.of_forall fun s =>
      ((hint s).sub (integrable_const _)).abs.aestronglyMeasurable) ?_
    ((hint _).add (integrable_const _)) ?_
  · refine hnb.mono fun s hs => ?_
    filter_upwards [hgood] with ω hω
    have h1 := height_nonneg hω s
    have h2 := height_mono hω hs
    have h3 := hm_le s hs
    have h4 := hm_nonneg s
    rw [Real.norm_eq_abs, abs_abs, anchor_height hω, anchor_height hω]
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  · filter_upwards [hcont] with ω hω
    exact continuous_abs.continuousAt.comp (hω.sub hm)

/-- **Part (a) of Q5d**, with no named input. -/
theorem hits : Hits.{u} := hits_of_continuous madContinuous

end TetrominoDeposition.Sh.UprightSecants.Decay
