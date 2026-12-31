/-
Le Chen. The generator at a site under a slope limit (I7, step (a)): the mean gain at y over
sticky time t, divided by t, tends to E_ν q₀(y) as t ↓ 0; with additivity in time
(`meanGain_add`) the mean gain is exactly t · E_ν q₀(y). Book, Chapter 14 with the identity
under ν.
-/
module

public import TetrominoDeposition.Speed.ShortError
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal

namespace TetrominoDeposition.Speed

open Graphical Cell Ages

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {u : ℝ} {ν : Measure (Profile ℝ)}

lemma physical_coe (X : Diagram Ω) {t : ℝ} (ht : 0 ≤ t) : (X.physical t : ℝ) = t / X.α :=
  Real.coe_toNNReal _ (div_nonneg ht X.pos.le)

lemma bump_integrable (hl : SlopeLimit X u ν) (t : ℝ) (y : ℤ) :
    Integrable (bump X u t y) (ν.prod X.law) := by
  haveI := hl.1
  haveI := X.prob
  exact ((gain_integrable hl t y).add (integrable_const (X.drift * t))).congr
    (Eventually.of_forall fun z => by
      simp only [Pi.add_apply]
      have := gain0_eq_bump X u t y z
      simp only [gain0] at this
      linarith)

/-- The multiple-ring part, divided by t, vanishes as t ↓ 0. -/
lemma mult_part_div_tendsto (hl : SlopeLimit X u ν) (y : ℤ) :
    Tendsto (fun t => (∫ z in pattern0 X ⁻¹' multipleSet (halo {y}) (X.physical t),
      bump X u t y z ∂(ν.prod X.law)) / t) (𝓝[>] 0) (𝓝 0) := by
  have hα := X.pos
  set κ := gradConst X u ν
  set g : ℝ → ℝ := fun t => κ / X.α * (-18 * ((t / X.α) * Real.log (t / X.α)) +
    (t / X.α) * Real.exp (Real.exp 2 * (3 * (t / X.α)))) with hg
  have hgc : Continuous g := by
    have h1 : Continuous fun t : ℝ => (t / X.α) * Real.log (t / X.α) :=
      Real.continuous_mul_log.comp (continuous_id.div_const _)
    simp only [hg]
    fun_prop
  have hg0 : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have := (hgc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [hg] using this
  refine squeeze_zero_norm' ?_ hg0
  have hev : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc 0 (X.α : ℝ) :=
    Ioc_mem_nhdsGT hα
  filter_upwards [hev] with t ht
  obtain ⟨ht0, htα⟩ := ht
  set ρ : ℝ := t / X.α with hρ
  have hρ0 : 0 < ρ := div_pos ht0 hα
  have hρ1 : ρ ≤ 1 := (div_le_one hα).2 htα
  have hlog : Real.log ρ ≤ 0 := Real.log_nonpos hρ0.le hρ1
  have hb := mult_part_le hl y t (M := -2 * Real.log ρ) (by linarith)
  rw [physical_coe X ht0.le] at hb
  have he : Real.exp (-(-2 * Real.log ρ)) = ρ ^ 2 := by
    rw [show -(-2 * Real.log ρ) = Real.log ρ + Real.log ρ by ring, Real.exp_add,
      Real.exp_log hρ0, sq]
  rw [he] at hb
  rw [Real.norm_eq_abs, abs_div, abs_of_pos ht0, div_le_iff₀ ht0]
  refine hb.trans (le_of_eq ?_)
  have ht : t = X.α * ρ := by rw [hρ]; field_simp
  simp only [hg, ← hρ]
  rw [ht]
  field_simp
  ring

/-- The generator at site y under ν. -/
theorem meanGain_div_tendsto (hl : SlopeLimit X u ν) (y : ℤ) :
    Tendsto (fun t => meanGain X u ν y t / t) (𝓝[>] 0) (𝓝 (∫ P, q0At X u y P ∂ν)) := by
  have := hl.1
  have := X.prob
  have hα := X.pos
  set Q := ∫ P, q0At X u y P ∂ν
  have hid : ∀ᶠ t in 𝓝[>] (0:ℝ), meanGain X u ν y t / t =
      (∫ z in pattern0 X ⁻¹' multipleSet (halo {y}) (X.physical t), bump X u t y z ∂(ν.prod X.law)) / t +
        Real.exp (-((halo {y}).card : ℝ) * (t / X.α)) * (((1 - X.α) * X.d + X.α * Q) / X.α) - X.drift := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have e1 : meanGain X u ν y t = ∫ z, bump X u t y z ∂(ν.prod X.law) - X.drift * t := by
      unfold meanGain
      rw [integral_congr_ae (Eventually.of_forall fun z => gain0_eq_bump X u t y z),
        integral_sub (bump_integrable hl t y) (integrable_const _), integral_const]
      simp
    rw [e1, bump_split hl y t, voidProb, physical_coe X ht.le]
    simp only [Ages.Diagram.drift]
    generalize Real.exp (-((halo {y}).card : ℝ) * (t / X.α)) = E
    field_simp
    ring
  refine Tendsto.congr' (EventuallyEq.symm hid) ?_
  have hlim : Q = 0 + Real.exp (-((halo {y}).card : ℝ) * (0 / X.α)) *
      (((1 - X.α) * X.d + X.α * Q) / X.α) - X.drift := by
    simp only [zero_div, mul_zero, Real.exp_zero, one_mul, zero_add, Ages.Diagram.drift]
    field_simp
    ring
  have hT : Tendsto (fun t => (∫ z in pattern0 X ⁻¹' multipleSet (halo {y}) (X.physical t),
      bump X u t y z ∂(ν.prod X.law)) / t +
        Real.exp (-((halo {y}).card : ℝ) * (t / X.α)) * (((1 - X.α) * X.d + X.α * Q) / X.α) - X.drift)
      (𝓝[>] 0) (𝓝 (0 + Real.exp (-((halo {y}).card : ℝ) * (0 / X.α)) *
        (((1 - X.α) * X.d + X.α * Q) / X.α) - X.drift)) := by
    refine ((mult_part_div_tendsto hl y).add ?_).sub tendsto_const_nhds
    refine Tendsto.mul ?_ tendsto_const_nhds
    exact ((Real.continuous_exp.comp ((continuous_const.mul
      (continuous_id.div_const _)))).tendsto 0).mono_left nhdsWithin_le_nhds
  convert hT using 2

lemma meanGain_zero (hl : SlopeLimit X u ν) (y : ℤ) : meanGain X u ν y 0 = 0 := by
  have := meanGain_add hl y le_rfl le_rfl
  rw [add_zero] at this
  linarith

lemma meanGain_nsmul (hl : SlopeLimit X u ν) (y : ℤ) {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    meanGain X u ν y (m * t) = m * meanGain X u ν y t := by
  induction m with
  | zero => simp [meanGain_zero hl y]
  | succ k ih =>
    push_cast
    rw [add_mul, one_mul, meanGain_add hl y (by positivity) ht, ih]
    ring

/-- The mean gain is linear in time: G(t) = t · E_ν q₀(y). -/
theorem meanGain_eq (hl : SlopeLimit X u ν) (y : ℤ) {t : ℝ} (ht : 0 ≤ t) :
    meanGain X u ν y t = t * ∫ P, q0At X u y P ∂ν := by
  rcases ht.eq_or_lt with h | h
  · rw [← h, meanGain_zero hl y, zero_mul]
  have hseq : Tendsto (fun m : ℕ => t / (m + 1)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun m =>
      show (0:ℝ) < t / (m + 1) by positivity⟩
    exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h1 := (meanGain_div_tendsto hl y).comp hseq
  have hconst : (fun m : ℕ => meanGain X u ν y (t / (m + 1)) / (t / (m + 1))) =
      fun _ => meanGain X u ν y t / t := by
    funext m
    have hm := meanGain_nsmul hl y (t := t / (m + 1)) (by positivity) (m + 1)
    push_cast at hm
    rw [show ((m:ℝ) + 1) * (t / (m + 1)) = t by field_simp] at hm
    rw [hm]
    field_simp
  rw [Function.comp_def, hconst] at h1
  have := tendsto_nhds_unique tendsto_const_nhds h1
  field_simp at this
  linarith

end TetrominoDeposition.Speed
