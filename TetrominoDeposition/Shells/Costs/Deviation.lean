/-
Le Chen. The exponential Markov bound for a sum of independent choices. Book, Chapter 16
(L:tt-bins, the middle part).
-/
module

public import Mathlib.Probability.Moments.Basic
public import Mathlib.Analysis.Complex.Exponential

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Shells.Costs

lemma exp_second (y : ℝ) : Real.exp y ≤ 1+y+y^2*Real.exp |y| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (y:ℂ) 2
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,Nat.factorial,
    Nat.cast_one,div_one,zero_add,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_one] at h
  have e : Complex.exp (y:ℂ)-(1+(y:ℂ)) = ((Real.exp y-(1+y):ℝ):ℂ) := by push_cast; ring
  rw [e,Complex.norm_real,Real.norm_eq_abs] at h
  linarith [le_abs_self (Real.exp y-(1+y))]

lemma exp_near {θ t : ℝ} (hθ : 0 < θ) (ht : 0 ≤ t) (ht' : t ≤ θ/2) (x : ℝ) :
    Real.exp (t*x) ≤ 1+t*x+t^2*(8/θ^2)*Real.exp (θ*|x|) := by
  let s := θ*|x|/2
  have hs : 0 ≤ s := by positivity
  have h₁ : s^2 ≤ 2*Real.exp s := by nlinarith [Real.quadratic_le_exp_of_nonneg hs]
  have h₂ : |t*x| ≤ s := by
    rw [abs_mul,abs_of_nonneg ht]
    have := mul_le_mul_of_nonneg_right ht' (abs_nonneg x)
    simp only [s]; linarith
  have h₃ : (t*x)^2 = t^2*(4/θ^2)*s^2 := by
    simp only [s,mul_pow,div_pow,sq_abs]; field_simp; ring
  have h₄ : Real.exp (θ*|x|) = Real.exp s*Real.exp s := by
    rw [← Real.exp_add]; congr 1; simp only [s]; ring
  have h₅ : (t*x)^2*Real.exp |t*x| ≤ t^2*(4/θ^2)*(2*Real.exp s)*Real.exp s := by
    rw [h₃]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by positivity)) (Real.exp_le_exp.mpr h₂)
      (Real.exp_pos _).le (by positivity)
  calc _ ≤ _ := exp_second (t*x)
    _ ≤ 1+t*x+t^2*(4/θ^2)*(2*Real.exp s)*Real.exp s := by linarith
    _ = _ := by rw [h₄]; ring

/-- The logarithm of the moment generating function near zero. -/
lemma mgf_near {θ A t : ℝ} (hθ : 0 < θ) (ht : 0 ≤ t) (ht' : t ≤ θ/2)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : AEMeasurable X μ) (hi : Integrable (fun ω => Real.exp (θ*|X ω|)) μ)
    (hA : ∫ ω, Real.exp (θ*|X ω|) ∂μ ≤ A) :
    Integrable X μ ∧ Integrable (fun ω => Real.exp (t*X ω)) μ ∧
      mgf X μ t ≤ Real.exp (t*(∫ ω, X ω ∂μ)+8*A/θ^2*t^2) := by
  have h₀ : Integrable X μ := (hi.const_mul (1/θ)).mono' hX.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs,div_mul_eq_mul_div,one_mul,le_div_iff₀ hθ]
      linarith [Real.add_one_le_exp (θ*|X ω|)])
  have h₁ : Integrable (fun ω => Real.exp (t*X ω)) μ :=
    hi.mono' (Real.measurable_exp.comp_aemeasurable (hX.const_mul t)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
        refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
        rw [abs_mul,abs_of_nonneg ht]
        exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  refine ⟨h₀,h₁,?_⟩
  have h₂ : Integrable (fun ω => 1+t*X ω) μ := (integrable_const _).add (h₀.const_mul t)
  have h₃ := hi.const_mul (t^2*(8/θ^2))
  calc mgf X μ t ≤ ∫ ω, (1+t*X ω)+t^2*(8/θ^2)*Real.exp (θ*|X ω|) ∂μ :=
        integral_mono h₁ (h₂.add h₃) fun ω => exp_near hθ ht ht' (X ω)
    _ = 1+t*(∫ ω, X ω ∂μ)+t^2*(8/θ^2)*∫ ω, Real.exp (θ*|X ω|) ∂μ := by
        rw [integral_add h₂ h₃,integral_add (integrable_const _) (h₀.const_mul t),
          integral_const_mul,integral_const_mul]
        simp
    _ ≤ 1+t*(∫ ω, X ω ∂μ)+t^2*(8/θ^2)*A := by gcongr
    _ = (t*(∫ ω, X ω ∂μ)+8*A/θ^2*t^2)+1 := by ring
    _ ≤ _ := Real.add_one_le_exp _

/-- Exponential Markov for a sum of independent variables with a common bound on an
exponential moment. The rate depends on this bound only. -/
theorem deviation {θ A ε : ℝ} (hθ : 0 < θ) (hA : 0 < A) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (n : ℕ) (X : Fin n → Ω → ℝ), iIndepFun X μ → (∀ i, AEMeasurable (X i) μ ∧
        Integrable (fun ω => Real.exp (θ*|X i ω|)) μ ∧ ∫ ω, Real.exp (θ*|X i ω|) ∂μ ≤ A) →
      μ.real {ω | ∑ i, (∫ ω, X i ω ∂μ)+n*ε ≤ ∑ i, X i ω} ≤ Real.exp (-(c*n)) := by
  let K := 8*A/θ^2
  have hK : 0 < K := by positivity
  let t := min (θ/2) (ε/(2*K))
  have ht : 0 < t := by positivity
  have ht₁ : t ≤ θ/2 := min_le_left _ _
  have ht₂ : K*t ≤ ε/2 := by
    calc K*t ≤ K*(ε/(2*K)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le
      _ = _ := by field_simp
  refine ⟨t*ε/2,by positivity,fun Ω _ μ _ n X hi hX => ?_⟩
  have hm := fun i => mgf_near hθ ht.le ht₁ (hX i).1 (hX i).2.1 (hX i).2.2
  have hint : Integrable (fun ω => Real.exp (t*(∑ i, X i) ω)) μ := by
    let Y := fun i => (hX i).1.mk
    have e : ∀ i, X i =ᵐ[μ] Y i := fun i => (hX i).1.ae_eq_mk
    have h := (hi.congr e).integrable_exp_mul_sum (t := t) (fun i => (hX i).1.measurable_mk)
      (s := Finset.univ) fun i _ => (hm i).2.1.congr ((e i).mono fun ω h => by
        change Real.exp (t*X i ω) = Real.exp (t*Y i ω); rw [h])
    refine h.congr ((ae_all_iff.mpr e).mono fun ω h => ?_)
    simp only [Finset.sum_apply,h]
  have h₁ := measure_ge_le_exp_mul_mgf (X := ∑ i, X i)
    (∑ i, (∫ ω, X i ω ∂μ)+n*ε) ht.le hint
  rw [hi.mgf_sum₀ (fun i => (hX i).1)] at h₁
  have h₂ : ∏ i, mgf (X i) μ t ≤ ∏ i, Real.exp (t*(∫ ω, X i ω ∂μ)+K*t^2) :=
    Finset.prod_le_prod₀ (fun i _ => mgf_nonneg) fun i _ => (hm i).2.2
  rw [← Real.exp_sum,Finset.sum_add_distrib,← Finset.mul_sum] at h₂
  simp only [Finset.sum_apply,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] at h₁ h₂
  refine h₁.trans ((mul_le_mul_of_nonneg_left h₂ (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h₃ : (n:ℝ)*t*(K*t) ≤ n*t*(ε/2) := mul_le_mul_of_nonneg_left ht₂ (by positivity)
  nlinarith

end TetrominoDeposition.Shells.Costs
