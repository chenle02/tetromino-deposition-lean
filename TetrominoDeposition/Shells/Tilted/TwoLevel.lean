/-
Le Chen. A variable above a value which is almost always at most b₀ and which has an
exponential tail beyond K. Its exponential moment is that of b₀ up to a small error. Book,
Chapter 16 (E:tt-mgf-mean).
-/
module

public import TetrominoDeposition.Shells.Diameter.Levels
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Shells.Tilted

open Diameter
open scoped Classical in
/-- b₀ outside E, and K plus the level variable on E. -/
def twoLevel {X : Type*} (s K b₀ : ℝ) (E : Set X) (T : ℕ → Set X) (x : X) : ℝ :=
  if x ∈ E then K + levelVar s T x else b₀

variable {X : Type*} [MeasurableSpace X]

lemma twoLevel_meas (s K b₀ : ℝ) {E : Set X} (hE : MeasurableSet E) {T : ℕ → Set X}
    (hT : ∀ n, MeasurableSet (T n)) : Measurable (twoLevel s K b₀ E T) := by
  classical
  exact Measurable.ite hE ((levelVar_meas s hT).const_add K) measurable_const

omit [MeasurableSpace X] in
lemma twoLevel_congr (s K b₀ : ℝ) {E : Set X} {T : ℕ → Set X} {x y : X} (h₀ : x ∈ E ↔ y ∈ E)
    (h : ∀ n, x ∈ T n ↔ y ∈ T n) : twoLevel s K b₀ E T x = twoLevel s K b₀ E T y := by
  unfold twoLevel
  rw [levelVar_congr s h]
  by_cases hx : x ∈ E
  · rw [ite_eq_left hx,ite_eq_left (h₀.mp hx)]
  · rw [ite_eq_right hx,ite_eq_right fun hy => hx (h₀.mpr hy)]

theorem two_level {μ : Measure X} [IsProbabilityMeasure μ] {E : Set X} (hE : MeasurableSet E)
    {T : ℕ → Set X} (hT : ∀ n, MeasurableSet (T n)) {s K b₀ δ C : ℝ} (hs : 0 < s) (hC : 0 < C)
    (hδ : μ.real E ≤ δ) (ht : ∀ n : ℕ, μ.real (T n) ≤ C * Real.exp (-(2*s*(n+1)))) :
    Integrable (fun x => Real.exp (s * twoLevel s K b₀ E T x)) μ ∧
    (∫ x, Real.exp (s * twoLevel s K b₀ E T x) ∂μ) ≤
      Real.exp (s*b₀) + Real.exp (s*(K+1)) * (δ + C*(1-Real.exp (-s))⁻¹) ∧
    ∀ᵐ x ∂μ, ∀ r : ℝ, (b₀ < r → x ∈ E) → (∀ n : ℕ, K+(n+1) < r → x ∈ T n) →
      r ≤ twoLevel s K b₀ E T x := by
  classical
  obtain ⟨hi,hb,hae⟩ := levels hT hC hs ht
  let L := fun x => Real.exp (s * levelVar s T x)
  have e : (fun x => Real.exp (s * twoLevel s K b₀ E T x)) =
      fun x => E.indicator (fun x => Real.exp (s*K) * L x) x +
        Eᶜ.indicator (fun _ => Real.exp (s*b₀)) x := by
    funext x
    by_cases hx : x ∈ E
    · rw [indicator_of_mem hx,indicator_of_notMem (by simpa using hx),add_zero,twoLevel,
        ite_eq_left hx,mul_add,Real.exp_add]
    · rw [indicator_of_notMem hx,indicator_of_mem (by simpa using hx),zero_add,twoLevel,
        ite_eq_right hx]
  have h₁ : Integrable (E.indicator (fun x => Real.exp (s*K) * L x)) μ :=
    (hi.const_mul _).indicator hE
  have h₂ : Integrable (Eᶜ.indicator (fun _ : X => Real.exp (s*b₀))) μ :=
    (integrable_const _).indicator hE.compl
  refine ⟨by rw [e]; exact h₁.add h₂,?_,?_⟩
  · have h₃ : Real.exp s * (1-μ.real E) ≤ ∫ x in Eᶜ, L x ∂μ := by
      have h₄ : ∫ x in Eᶜ, Real.exp s ∂μ = Real.exp s * (1-μ.real E) := by
        rw [setIntegral_const,smul_eq_mul,probReal_compl_eq_one_sub hE,mul_comm]
      rw [← h₄]
      refine setIntegral_mono (integrable_const _).integrableOn hi.integrableOn fun x => ?_
      refine Real.exp_le_exp.mpr ?_
      have := one_le_levelVar hs T x
      change s ≤ s*levelVar s T x
      nlinarith
    have h₅ := integral_add_compl hE hi
    have h₆ : ∫ x in E, L x ∂μ ≤ Real.exp s*(δ+C*(1-Real.exp (-s))⁻¹) := by
      unfold levelBound at hb
      have := mul_le_mul_of_nonneg_left hδ (Real.exp_pos s).le
      change _ + ∫ x in Eᶜ, L x ∂μ = _ at h₅
      change ∫ x in E, L x ∂μ + _ = _ at h₅
      nlinarith
    rw [e,integral_add h₁ h₂,integral_indicator hE,integral_indicator hE.compl,
      integral_const_mul,setIntegral_const,smul_eq_mul,add_comm]
    refine add_le_add ?_ ?_
    · exact mul_le_of_le_one_left (Real.exp_pos _).le measureReal_le_one
    · refine (mul_le_mul_of_nonneg_left h₆ (Real.exp_pos _).le).trans_eq ?_
      rw [← mul_assoc,← Real.exp_add]
      congr 2
      ring
  · filter_upwards [hae] with x hx r h₃ h₄
    unfold twoLevel
    split_ifs with hE'
    · have := hx (r-K) fun n hn => h₄ n (by linarith)
      linarith
    · exact not_lt.mp fun h => hE' (h₃ h)

end TetrominoDeposition.Shells.Tilted
