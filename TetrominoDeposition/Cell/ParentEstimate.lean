/-
Le Chen. Clipping, averaging translated children and testing the parent. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.FlagEstimate

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}
  {T t s d l u h : Time} {i j k n : ℕ}
  {a w x y m z q p c A B C S R H Y π D₀ : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g : Film}
  {F G U V : Film → ℝ}
  {b : Bool} {W L : ℕ} {D : Ω → Counts × Marks}

variable {F₀ : Ω → ℝ} {Y₀ : Ω × Ω → ℝ}

lemma flag_mass (hy : IdentDistrib Y₀ F₀ (P.prod P) P) (b : Bool) (m : ℝ) (hh : H < z/q) :
    P.real (missedFlag P F₀ Y₀ b m z q) + P.real (falseFlag P F₀ Y₀ b m z q) ≤
      2*(P.prod P).real (gapEvent F₀ Y₀ H) := by
  obtain ⟨hu,hv⟩ := flag_meas hy b m z q
  have hg := gap_meas hy H
  have ht := (second_cost hy.aemeasurable_fst b m z q).1
  have h₁ := (integrable_const (1:ℝ)).indicator₀ hu
  have h₂ := (integrable_const (1:ℝ)).indicator₀ hv
  have h₃ : Integrable (gapHit F₀ Y₀ H) (P.prod P) := (integrable_const _).indicator₀ hg
  have he := integral_mono_ae (h₁.add h₂) (h₃.integral_prod_left.const_mul 2)
    (by filter_upwards [ht.prod_right_ae,h₃.prod_right_ae] with ω hi hj
        exact flag_point hh ω hi hj)
  simp only [Pi.add_apply] at he
  rw [integral_add h₁ h₂,integral_const_mul,← integral_prod _ h₃] at he
  simp only [gapHit,integral_indicator₀ hu,integral_indicator₀ hv,integral_indicator₀ hg,
    setIntegral_const,smul_eq_mul,mul_one] at he
  exact he

lemma flag_cost (hy : IdentDistrib Y₀ F₀ (P.prod P) P) (hh : H < z/q)
    (hd : 1 ≤ D₀) (hr : 0 < R) (hp : 0 < π)
    (hm : sideMass P F₀ b m ((1-2/q)*z) ≤ D₀*π)
    (hg : (P.prod P).real (gapEvent F₀ Y₀ H) ≤ R^(-(10000:ℝ))*π) :
    (∫ ω, parentFlag P Y₀ b m z q ω ∂P) ≤ 8*D₀*π ∧
    P.real (missedFlag P F₀ Y₀ b m z q) + P.real (falseFlag P F₀ Y₀ b m z q) ≤
      8*D₀*R^(-(10000:ℝ))*π := by
  refine ⟨(parent_mean hy b m z q).trans ?_,(flag_mass hy b m hh).trans ?_⟩
  · linarith only [hm,mul_pos (show 0 < D₀ by linarith) hp]
  have he := mul_le_mul_of_nonneg_right hd (show 0 ≤ R^(-(10000:ℝ))*π by positivity)
  linarith only [hg,he,show 0 ≤ R^(-(10000:ℝ))*π by positivity]

end Chord

end TetrominoDeposition.Cell
