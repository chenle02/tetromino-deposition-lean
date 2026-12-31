/-
Le Chen. The profile read by `SlopeLimit`: the straight output at age t, slope removed and
pinned at zero. Its gradients are the gradients minus u (every ω). On good clocks it is a flow
profile, each coordinate of which is constant just right of each age; dyadic approximation
from the right then makes it jointly AE-measurable in (t, ω). Book, Chapter 14 (M8, M9).
-/
module

public import TetrominoDeposition.Speed.AverageMeasurable
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace TetrominoDeposition.Speed

open Graphical Cell Ages

universe v

variable {Ω : Type v} [MeasurableSpace Ω] (X : Diagram Ω)

/-- The profile in `SlopeLimit`. -/
def slopeProfile (u t : ℝ) (ω : Ω) : Profile ℝ := repin (fun i => X.score 0 t u i ω)

lemma slopeProfile_zero (u t : ℝ) (ω : Ω) : slopeProfile X u t ω 0 = 0 := by
  simp [slopeProfile, repin]

/-- Gradients of the profile are the gradients minus the slope. -/
lemma grad_slopeProfile (u t : ℝ) (ω : Ω) (j : ℤ) :
    grad (slopeProfile X u t ω) j = X.gradient 0 t u j ω - u := by
  have hd : X.d ≠ 0 := (d_pos X).ne'
  simp only [grad, slopeProfile, repin, Diagram.score, Diagram.gradient, bond, scores]
  field_simp
  ring

/-- The flow from the straight start, read at age t. -/
def straightFlow (u t : ℝ) (ω : Ω) : Profile ℝ :=
  flow realStep (X.N ω) (marks (X.B ω)) 0 (fun y : ℤ => u / X.d * y) (X.physical t)

/-- The flow form of the profile, defined for every ω. -/
def flowProfile (u t : ℝ) (ω : Ω) : Profile ℝ := fun i =>
  X.d * (straightFlow X u t ω i - u / X.d * i) - X.d * (straightFlow X u t ω 0 - u / X.d * 0)

lemma slopeProfile_eq {ω : Ω} (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) (u t : ℝ) :
    slopeProfile X u t ω = flowProfile X u t ω := by
  funext i
  have e : (X.slab 0 t).val.2 = X.physical t := by rw [slab_zero_eq]; rfl
  simp only [slopeProfile, repin, Diagram.score, flowProfile, straightFlow]
  rw [lineScore_flow hn hd, lineScore_flow hn hd, slab_zero_start, e]
  ring

lemma flowProfile_measurable (u t : ℝ) (i : ℤ) : Measurable (fun ω => flowProfile X u t ω i) := by
  have m (x : ℤ) : Measurable (fun ω => straightFlow X u t ω x) :=
    (flowAt_measurable 0 (X.physical t) x).comp
      ((record_measurable X).prodMk measurable_const)
  exact (measurable_const.mul ((m i).sub measurable_const)).sub
    (measurable_const.mul ((m 0).sub measurable_const))

/-- On good clocks each coordinate is constant just right of each age, and at it. -/
lemma flowProfile_right {ω : Ω} (hn : good (X.N ω)) (u t : ℝ) (i : ℤ) :
    ∀ᶠ s in 𝓝[≥] t, flowProfile X u s ω i = flowProfile X u t ω i := by
  have hr : ∀ᶠ s in 𝓝[>] t, flowProfile X u s ω i = flowProfile X u t ω i := by
    filter_upwards [flow_right_const X hn (marks (X.B ω)) (fun y : ℤ => u / X.d * y) i t,
      flow_right_const X hn (marks (X.B ω)) (fun y : ℤ => u / X.d * y) 0 t] with s h1 h0
    simp only [flowProfile, straightFlow]
    rw [h1, h0]
  rw [← insert_Ioi, nhdsWithin_insert]
  exact Filter.eventually_sup.2 ⟨by simp, hr⟩

/-- The dyadic point at or right of t. -/
def dyadic (n : ℕ) (t : ℝ) : ℝ := ⌈t * 2 ^ n⌉ / 2 ^ n

lemma dyadic_tendsto (t : ℝ) : Tendsto (fun n => dyadic n t) atTop (𝓝[≥] t) := by
  have hp (n : ℕ) : (0:ℝ) < 2 ^ n := by positivity
  have hge (n : ℕ) : t ≤ dyadic n t := by
    unfold dyadic
    rw [le_div_iff₀ (hp n)]
    exact Int.le_ceil _
  have hlt (n : ℕ) : dyadic n t ≤ t + 1 / 2 ^ n := by
    unfold dyadic
    rw [div_le_iff₀ (hp n), add_mul, one_div, inv_mul_cancel₀ (hp n).ne']
    exact (Int.ceil_lt_add_one _).le
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hge⟩
  have h1 : Tendsto (fun n : ℕ => ((2:ℝ) ^ n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have h0 : Tendsto (fun n : ℕ => t + 1 / (2:ℝ) ^ n) atTop (𝓝 t) := by
    have := (tendsto_const_nhds (x := t)).add h1
    rw [add_zero] at this
    simpa only [one_div] using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 hge hlt

lemma dyadic_measurable (n : ℕ) (u : ℝ) (i : ℤ) :
    Measurable (fun z : ℝ × Ω => flowProfile X u (dyadic n z.1) z.2 i) := by
  have hc : Measurable (fun p : ℤ × Ω => flowProfile X u ((p.1 : ℝ) / 2 ^ n) p.2 i) := by
    apply measurable_from_prod_countable_right
    intro k
    exact flowProfile_measurable X u ((k : ℝ) / 2 ^ n) i
  have hm : Measurable (fun z : ℝ × Ω => (⌈z.1 * 2 ^ n⌉, z.2)) :=
    Measurable.prodMk ((Int.measurable_ceil (R := ℝ)).comp
      (measurable_fst.mul_const ((2:ℝ) ^ n))) measurable_snd
  have e : (fun z : ℝ × Ω => flowProfile X u (dyadic n z.1) z.2 i) =
      (fun p : ℤ × Ω => flowProfile X u ((p.1 : ℝ) / 2 ^ n) p.2 i) ∘
        (fun z : ℝ × Ω => (⌈z.1 * 2 ^ n⌉, z.2)) := by
    funext z
    simp only [Function.comp_apply, dyadic]
  rw [e]
  exact hc.comp hm

/-- Joint AE-measurability of the profile in (age, clocks). -/
lemma slopeProfile_aemeasurable (μ : Measure ℝ) [SFinite μ] (u : ℝ) :
    AEMeasurable (fun z : ℝ × Ω => slopeProfile X u z.1 z.2) (μ.prod X.law) := by
  refine AEMeasurable.of_eval fun i => ?_
  refine aemeasurable_of_tendsto_metrizable_ae'
    (fun n => (dyadic_measurable X n u i).aemeasurable) ?_
  have hg := search_event X.clocks.1
  have hg' : ∀ᵐ z ∂(μ.prod X.law), good (X.N z.2) ∧ exactDepth (X.N z.2) :=
    Measure.quasiMeasurePreserving_snd.ae hg
  filter_upwards [hg'] with z hz
  rw [slopeProfile_eq X hz.1 hz.2]
  exact tendsto_nhds_of_eventually_eq ((dyadic_tendsto z.1).eventually
    (flowProfile_right X hz.1 u z.1 i))

/-- AE-measurability in the clocks at a fixed age. -/
lemma slopeProfile_aemeasurable_at (u t : ℝ) :
    AEMeasurable (slopeProfile X u t) X.law := by
  refine ⟨flowProfile X u t, Measurable.of_eval fun i => flowProfile_measurable X u t i, ?_⟩
  filter_upwards [search_event X.clocks.1] with ω hω
  exact slopeProfile_eq X hω.1 hω.2 u t

end TetrominoDeposition.Speed
