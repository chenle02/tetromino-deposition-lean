/-
Le Chen. The local launch rate q₀ and the speed along the slope profile (I7, step (c)). In
sticky, slope-removed units q₀(P) = max(d, w(0)+u, −w(−1)−u) with w = grad P. Its mean along
the slope profile at age r is the right derivative of the mean score, its time integral is the
mean score, and X.mean p u / p → X.speed u (CommonVelocity). The slope-removed gradient has
mean zero. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Speed.GradientMoment
public import TetrominoDeposition.Cell.VelocityClosure
public import TetrominoDeposition.Speed.SlopeProfile

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace TetrominoDeposition.Speed

open Graphical Cell Ages

universe v

variable {Ω : Type v} [MeasurableSpace Ω] (X : Diagram Ω)

/-- The local launch rate at site 0, sticky units, slope u removed. -/
def q0 (u : ℝ) (P : Profile ℝ) : ℝ := max X.d (max (grad P 0 + u) (-grad P (-1) - u))

lemma q0_continuous (u : ℝ) : Continuous (q0 X u) := by
  unfold q0 grad
  fun_prop

lemma q0_local (u : ℝ) (P Q : Profile ℝ) (h : EqOn P Q ({-1, 0, 1} : Finset ℤ)) :
    q0 X u P = q0 X u Q := by
  have h1 : P 1 = Q 1 := h (by simp)
  have h0 : P 0 = Q 0 := h (by simp)
  have hm : P (-1) = Q (-1) := h (by simp)
  simp only [q0, grad]
  norm_num
  rw [h1, h0, hm]

lemma q0_sub_nonneg (u : ℝ) (P : Profile ℝ) : 0 ≤ q0 X u P - (grad P 0 + u) :=
  sub_nonneg.2 (le_max_of_le_right (le_max_left _ _))

lemma q0_add_nonneg (u : ℝ) (P : Profile ℝ) : 0 ≤ q0 X u P + (grad P (-1) + u) := by
  have : -grad P (-1) - u ≤ q0 X u P := le_max_of_le_right (le_max_right _ _)
  linarith

/-- The mean ratio converges to the sticky speed. -/
theorem mean_ratio_tendsto (u : ℝ) :
    Tendsto (fun p : ℝ => X.mean p u / p) atTop (𝓝 (X.speed u)) := by
  have hd0 : 0 < X.d := d_pos X
  have hα : (X.α : ℝ) = X.d * X.d := (Real.mul_self_sqrt X.pos.le).symm
  have hcv := (commonVelocity.{v} (cellLaw X.α) (cell_interacts X.pos) Ω X.law X.N
    (marks ∘ X.B) (cell_inputs X.clocks)).2.1 .output (u / X.d) 0
  have hm := hcv.2
  have hφ : Tendsto (fun p : ℝ => X.physical p) atTop atTop := by
    refine Real.tendsto_toNNReal_atTop.comp ?_
    exact tendsto_id.atTop_div_const X.pos
  have hl := (hm.comp hφ).const_mul (X.d / X.α) |>.sub_const X.drift
  have he : X.d / X.α * velocity X.law X.N (marks ∘ X.B) (u / X.d) - X.drift = X.speed u := by
    unfold Diagram.speed
    rw [hα]; field_simp
  rw [he] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with p hp
  have hpp : (X.physical p : ℝ) = p / X.α := Real.coe_toNNReal _ (div_nonneg hp.le X.pos.le)
  have hm' : meanAt X u p = ∫ ω, scoreFromZero X.N (marks ∘ X.B) .output (u / X.d) 0
      (X.physical p) ω ∂X.law := rfl
  simp only [Function.comp, meanRatio]
  rw [mean_eq, hm', hpp]
  have hαp : (0:ℝ) < X.α := X.pos
  field_simp

/-- The mean launch rate along the slope profile is the right derivative of the mean score. -/
theorem rate_q0 (u : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    X.d * rateAt X u r - X.drift = ∫ ω, q0 X u (slopeProfile X u r ω) ∂X.law := by
  have hd0 : 0 < X.d := d_pos X
  have ht : 0 ≤ r / X.α := div_nonneg hr X.pos.le
  set t' := r / X.α with ht'
  set v := u / X.d
  set S := fun ω => scoreProfile X.N X.B v t' ω
  have p0 := profile_integrable X u t' 0
  have p1 := profile_integrable X u t' 1
  have pm := profile_integrable X u t' (-1)
  set G := fun ω => max (S ω 0 + 1) (max (S ω 1 + v) (S ω (-1) - v))
  have iG : Integrable G X.law :=
    ((p0.add (integrable_const 1)).sup ((p1.add (integrable_const v)).sup
      (pm.sub (integrable_const v))))
  have hgen := genAt_eq X u t' ht
  have hlaunch : readMean X.law X.N X.B v ((fun h : Profile ℝ => h 0) ∘ siteLaunch v (0, true)) t' -
      readMean X.law X.N X.B v (fun h : Profile ℝ => h 0) t' = ∫ ω, (G ω - S ω 0) ∂X.law := by
    unfold readMean
    rw [integral_sub iG p0]
    congr 1
  have hrate : rateAt X u r = (∫ ω, (G ω - S ω 0) ∂X.law) + (1 - X.α) / X.α := by
    unfold rateAt
    have hα : (X.α : ℝ) ≠ 0 := X.pos.ne'
    rw [← ht', hgen, hlaunch]
    field_simp
  have hpt (ω : Ω) : q0 X u (slopeProfile X u r ω) = X.d * (G ω - S ω 0) := by
    simp only [q0, grad_slopeProfile, gradient_profile]
    simp only [G, S, v, ← ht', zero_add, show (-1:ℤ) + 1 = 0 by norm_num]
    rw [← max_sub_sub_right, ← max_sub_sub_right, mul_max_of_nonneg _ _ hd0.le,
      mul_max_of_nonneg _ _ hd0.le]
    congr 1
    · ring
    · congr 1 <;> ring
  rw [hrate, integral_congr_ae (Eventually.of_forall hpt), integral_const_mul]
  unfold Diagram.drift
  ring

lemma rate_q0_integrableOn (u : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    IntegrableOn (fun r => ∫ ω, q0 X u (slopeProfile X u r ω) ∂X.law) (Icc 0 T) := by
  have hi := (rate_integrable X u hT)
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT] at hi
  refine IntegrableOn.congr_fun ((hi.const_mul X.d).sub (integrableOn_const (by simp)))
    (fun r hr => rate_q0 X u hr.1) measurableSet_Icc

/-- The time integral of the mean launch rate is the mean score gained. -/
theorem integral_rate_q0 (u : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∫ r in Icc 0 T, (∫ ω, q0 X u (slopeProfile X u r ω) ∂X.law) = X.mean T u - X.mean 0 u := by
  have hi := rate_integrable X u hT
  rw [setIntegral_congr_fun measurableSet_Icc (fun r hr => (rate_q0 X u hr.1).symm),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_sub (hi.const_mul X.d) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, rate_ftc X u hT, mean_eq, mean_eq]
  simp
  ring

/-- The slope-removed gradient of the slope profile has mean zero. -/
theorem integral_grad_slopeProfile (u r : ℝ) (j : ℤ) :
    ∫ ω, grad (slopeProfile X u r ω) j ∂X.law = 0 := by
  have hd0 : 0 < X.d := d_pos X
  set t' := r / X.α
  set v := u / X.d
  have hL := (scoreLaws.{v}.2.2 (cellLaw X.α) Ω X.law X.N (marks ∘ X.B)
    (cell_inputs X.clocks)).1
  have hΦ : Measurable (fun T : ScoreField => (T 0 (initialWindow t'.toNNReal) .output v).1) := by
    fun_prop
  have hS (y : ℤ) : ∫ ω, scoreProfile X.N X.B v t' ω y ∂X.law =
      ∫ ω, scoreProfile X.N X.B v t' ω 0 ∂X.law := by
    have hI := ((hL y).comp hΦ).integral_eq
    simpa [scoreProfile, scoreFromZero, shift, scores, Function.comp] using hI
  have e (ω : Ω) : grad (slopeProfile X u r ω) j = X.d *
      (scoreProfile X.N X.B v t' ω (j+1) - scoreProfile X.N X.B v t' ω j) := by
    rw [grad_slopeProfile, gradient_profile]
    simp only [v, t']
    field_simp
    ring
  rw [integral_congr_ae (Eventually.of_forall e), integral_const_mul,
    integral_sub (profile_integrable X u t' _) (profile_integrable X u t' _), hS (j+1), hS j]
  simp

end TetrominoDeposition.Speed
