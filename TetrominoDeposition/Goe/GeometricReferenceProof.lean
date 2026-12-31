/-
Le Chen.
-/
module

public import TetrominoDeposition.Goe.GeoModelTarget
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Order.Monotone

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace TetrominoDeposition.Goe
namespace Geo

/-- Fair weights exist. -/
theorem fairWeights_exists : ∃ (T : Type) (_ : MeasurableSpace T) (μ : Measure T)
    (_ : IsProbabilityMeasure μ) (w : T → Weights), FairWeights μ w :=
  ⟨Weights, inferInstance, Measure.infinitePi fun _ => geometricMeasure half, inferInstance, id,
    measurable_id, fun u => ⟨(measurable_pi_apply u).aemeasurable, Measure.infinitePi_map_eval _ u⟩,
    iIndepFun_infinitePi (P := fun _ : ℤ × ℤ => geometricMeasure half) (X := fun _ x => x)
      fun _ => measurable_id⟩

end Geo

/-- A distribution function that agrees with a continuous function at its points of continuity
agrees with it everywhere. -/
private theorem cdf_eq_of_continuity {ν : Measure ℝ} [IsProbabilityMeasure ν] {G : ℝ → ℝ}
    (hG : Continuous G) (h : ∀ z, ν {z} = 0 → ν.real (Iic z) = G z) (z : ℝ) :
    ν.real (Iic z) = G z := by
  have dense : Dense {x | ContinuousAt (cdf ν) x} := by
    have c : Set.Countable {x | ¬ ContinuousAt (cdf ν) x} :=
      (cdf ν).mono.countable_not_continuousAt
    refine (c.dense_compl ℝ).mono fun x hx => ?_
    exact not_not.1 hx
  have eq : ∀ x, ContinuousAt (cdf ν) x → cdf ν x - G x = 0 := by
    intro x hx
    have null : ν {x} = 0 := by
      rw [← measure_cdf ν, StieltjesFunction.measure_singleton,
        (cdf ν).mono.continuousAt_iff_leftLim_eq_rightLim.1 hx, StieltjesFunction.rightLim_eq]
      simp
    rw [cdf_eq_real, h x null, sub_self]
  have lim : Tendsto (fun x => cdf ν x - G x) (𝓝[>] z) (𝓝 (cdf ν z - G z)) :=
    (((cdf ν).right_continuous z).mono_left (nhdsWithin_mono z Ioi_subset_Ici_self)).sub
      (hG.continuousAt.mono_left nhdsWithin_le_nhds)
  have freq : ∃ᶠ x in 𝓝[>] z, cdf ν x - G x ∈ ({0} : Set ℝ) := by
    rw [frequently_iff]
    intro U hU
    obtain ⟨u, hu, sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hU
    obtain ⟨x, hx, hzu⟩ := dense.exists_between hu
    exact ⟨x, sub hzu, eq x hx⟩
  have := isClosed_singleton.mem_of_frequently_of_tendsto freq lim
  rw [← cdf_eq_real]
  linarith [mem_singleton_iff.1 this]

/-- **The short reference from the geometric model.** -/
theorem shortFromGeo : ShortFromGeo := by
  intro evolution onePoint continuity
  obtain ⟨T, _, μ, _, w, fair⟩ := Geo.fairWeights_exists
  obtain ⟨φ, Ω, _, P, _, k, mono, step, lim⟩ := evolution T μ w fair
  set X : Ω → ℝ := fun ω => forward (k 1 ω) (fun _ => 0) 0 with hX
  have mX : AEMeasurable X P := lim.aemeasurable_limit
  have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff mX).2 inferInstance
  have c0 : (0 : ℝ) < 4 ^ (1 / 3 : ℝ) := by positivity
  have scales : Tendsto (fun m => Geo.scale (φ m)) atTop atTop := by
    refine tendsto_atTop_mono (fun m => ?_) mono.tendsto_atTop
    have := (φ m).lt_two_pow_self
    simp only [Geo.scale]; omega
  have cdfX : ∀ z : ℝ, (P.map X).real (Iic z) = goeCdf ((4 : ℝ) ^ (1 / 3 : ℝ) * z) := by
    refine cdf_eq_of_continuity (continuity.comp (continuous_const_mul _)) fun z hz => ?_
    have a := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' lim.tendsto
      (E := Iic z) (by simpa [frontier_Iic] using hz)
    have b := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp a
    refine tendsto_nhds_unique (b.congr fun m => ?_) ((onePoint T μ w fair z).comp scales)
    change (μ.map (fun τ => Geo.flatScaled (Geo.scale (φ m)) (w τ)) (Iic z)).toReal = _
    rw [Measure.map_apply_of_aemeasurable (lim.forall_aemeasurable m) measurableSet_Iic]
    rfl
  have mc : Measurable fun x : ℝ => (4 : ℝ) ^ (1 / 3 : ℝ) * x := measurable_const_mul _
  refine ⟨(P.map X).map fun x => (4 : ℝ) ^ (1 / 3 : ℝ) * x,
    (Measure.isProbabilityMeasure_map_iff mc.aemeasurable).2 inferInstance, ?_, Ω, _, P, inferInstance, k, step, ?_⟩
  · intro s
    rw [map_measureReal_apply mc measurableSet_Iic]
    have e : (fun x : ℝ => (4 : ℝ) ^ (1 / 3 : ℝ) * x) ⁻¹' Iic s =
        Iic (s / (4 : ℝ) ^ (1 / 3 : ℝ)) := by
      ext x; rw [mem_preimage, mem_Iic, mem_Iic, le_div_iff₀ c0, mul_comm]
    rw [e, cdfX, mul_div_cancel₀ _ c0.ne']
  · have md : Measurable fun x : ℝ => (4 : ℝ) ^ (-(1 / 3) : ℝ) * x := measurable_const_mul _
    refine ⟨mX, md.aemeasurable, ?_⟩
    rw [Measure.map_map md mc]
    have e : ((fun x : ℝ => (4 : ℝ) ^ (-(1 / 3) : ℝ) * x) ∘
        fun x => (4 : ℝ) ^ (1 / 3 : ℝ) * x) = id := by
      funext x
      simp only [Function.comp_apply, id]
      rw [← mul_assoc, ← Real.rpow_add (by norm_num)]
      simp
    rw [e, Measure.map_id]

end TetrominoDeposition.Goe
