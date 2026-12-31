/-
Le Chen. Numerical and integral bounds for the variance step. Book, Chapter 16.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Shells.Tilted

/-- V on the good event; elsewhere the fourth moments. -/
lemma split_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Ω → ℝ} {Bad : Set Ω} {V l : ℝ} (hV : 0 ≤ V) (hl : 0 < l)
    (hi : Integrable F μ) (hi' : Integrable (fun w => F w^2) μ)
    (h : ∀ᵐ w ∂μ, w ∉ Bad → F w ≤ V) :
    ∫ w, F w ∂μ ≤ V+l*μ.real Bad+(∫ w, F w^2 ∂μ)/l := by
  let B := toMeasurable μ Bad
  have hB : MeasurableSet B := measurableSet_toMeasurable _ _
  have e : μ.real B = μ.real Bad := by rw [measureReal_def,measureReal_def,measure_toMeasurable]
  have hj : Integrable (B.indicator fun _ => l) μ := (integrable_const l).indicator hB
  have h₁ : ∫ w, F w ∂μ ≤ ∫ w, (V+B.indicator (fun _ => l) w+F w^2/l) ∂μ := by
    refine integral_mono_ae hi (((integrable_const V).add hj).add (hi'.div_const l)) ?_
    filter_upwards [h] with w hw
    have h₂ : 0 ≤ F w^2/l := by positivity
    by_cases hb : w ∈ B
    · simp only [indicator_of_mem hb]
      rcases le_total (F w) l with h₃|h₃
      · linarith
      · have : F w ≤ F w^2/l := by
          rw [le_div_iff₀ hl]
          nlinarith
        linarith
    · simp only [indicator_of_notMem hb]
      linarith [hw fun k => hb (subset_toMeasurable _ _ k)]
  refine h₁.trans (le_of_eq ?_)
  have h₂ : Integrable (fun w => V+B.indicator (fun _ => l) w) μ := (integrable_const V).add hj
  rw [integral_add h₂ (hi'.div_const l),
    integral_add (integrable_const V) hj,integral_const,integral_indicator_const _ hB,e,
    integral_div]
  simp [mul_comm]

/-- A stretched exponential in a power of m beats every power of m. -/
lemma power_decay {c ν : ℝ} (hc : 0 < c) (hν : 0 < ν) (j : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ x : ℝ, 1 ≤ x → x^j*Real.exp (-(c*x^ν)) ≤ A := by
  let k := ⌈j/ν⌉₊
  refine ⟨k.factorial/c^k,by positivity,fun x hx => ?_⟩
  have hx₀ : 0 < x := by linarith
  have h₁ : x^j ≤ (x^ν)^k := by
    rw [← Real.rpow_natCast x j,← Real.rpow_natCast (x^ν) k,← Real.rpow_mul hx₀.le]
    refine Real.rpow_le_rpow_of_exponent_le hx ?_
    have h₂ := Nat.le_ceil (j/ν)
    rw [div_le_iff₀ hν] at h₂
    linarith
  have h₂ := Real.pow_div_factorial_le_exp (c*x^ν) (by positivity) k
  rw [div_le_iff₀ (by positivity),mul_pow] at h₂
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  calc x^j*c^k ≤ (x^ν)^k*c^k := mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ ≤ _ := by linarith

/-- The choice Y = m^ε. All quantities are divided by the scale b(r); below, b is an exponent. -/
lemma power_choice {θ b : ℝ} (hθ : 0 < θ) (hb : b ≤ 1/2) :
    ∃ ε δ : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ (A G : ℝ), 0 ≤ A → 0 ≤ G → ∀ x : ℝ, 1 ≤ x →
      A*((x^(-θ)*(G*x*x^ε)+G*x^b*x^ε)*(G*x*x^ε+x*(G*x^ε))+x*(G*x^ε)^2) ≤
        5*A*G^2*x^(2-δ) := by
  let η := min θ (1/2)
  have hη : 0 < η := lt_min hθ (by norm_num)
  have hη₁ : η ≤ θ := min_le_left _ _
  have hη₂ : η ≤ 1/2 := min_le_right _ _
  refine ⟨η/4,η/2,by positivity,by linarith,by positivity,by linarith,?_⟩
  intro A G hA hG x hx
  have hx₀ : 0 < x := by linarith
  have p : ∀ s, s ≤ 2-η/2 → x^s ≤ x^(2-η/2) := fun s hs =>
    Real.rpow_le_rpow_of_exponent_le hx hs
  have e₁ : x^(-θ)*x*x^(η/4)*(x*x^(η/4)) = x^(2-θ+η/2) := by
    nth_rewrite 2 [← Real.rpow_one x]
    nth_rewrite 4 [← Real.rpow_one x]
    rw [← Real.rpow_add hx₀,← Real.rpow_add hx₀,← Real.rpow_add hx₀,← Real.rpow_add hx₀]
    congr 1
    ring
  have e₂ : x^b*x^(η/4)*(x*x^(η/4)) = x^(1+b+η/2) := by
    nth_rewrite 3 [← Real.rpow_one x]
    rw [← Real.rpow_add hx₀,← Real.rpow_add hx₀,← Real.rpow_add hx₀]
    congr 1
    ring
  have e₃ : x*(x^(η/4)*x^(η/4)) = x^(1+η/2) := by
    nth_rewrite 1 [← Real.rpow_one x]
    rw [← Real.rpow_add hx₀,← Real.rpow_add hx₀]
    congr 1
    ring
  have h₁ := p (2-θ+η/2) (by linarith)
  have h₂ := p (1+b+η/2) (by linarith)
  have h₃ := p (1+η/2) (by linarith)
  calc _ = A*G^2*(2*(x^(-θ)*x*x^(η/4)*(x*x^(η/4)))+2*(x^b*x^(η/4)*(x*x^(η/4)))+
        x*(x^(η/4)*x^(η/4))) := by ring
    _ = A*G^2*(2*x^(2-θ+η/2)+2*x^(1+b+η/2)+x^(1+η/2)) := by rw [e₁,e₂,e₃]
    _ ≤ A*G^2*(5*x^(2-η/2)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

end TetrominoDeposition.Shells.Tilted
