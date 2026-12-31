/-
Le Chen. A uniform positive mean gives a strict bound for the negative exponential. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.DeficitTaylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

universe u

lemma deficit_strict {τ c C : ℝ} (hτ : 0 < τ) (hc : 0 < c) (hC : 0 < C) :
    ∃ d rate : ℝ, 0 < d ∧ 0 < rate ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {Y : Ω → ℝ}, Integrable Y P → c ≤ (∫ ω, Y ω ∂P) →
        Integrable (fun ω => Real.exp (τ*|Y ω|)) P →
        (∫ ω, Real.exp (τ*|Y ω|) ∂P) ≤ C →
        Integrable (fun ω => Real.exp (-rate*Y ω)) P ∧
          (∫ ω, Real.exp (-rate*Y ω) ∂P) ≤ Real.exp (-d) := by
  let r := min 1 (τ*c/(8*C))
  have hr : 0 < r := lt_min zero_lt_one (by positivity)
  have hu : r ≤ 1 := min_le_left _ _
  have ha : r*(8*C) ≤ τ*c := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let rate := r*τ/2
  have hp : 0 < rate := by unfold rate; positivity
  have hb : 2*r^2*C ≤ rate*c/2 := by
    unfold rate
    linarith only [mul_le_mul_of_nonneg_left ha hr.le]
  refine ⟨rate*c/2,rate,by positivity,hp,?_⟩
  intro Ω _ P _ Y hi hm he hl
  have h₁ : Integrable (fun ω => 1 + -rate*Y ω) P :=
    (integrable_const _).add (hi.const_mul _)
  have h₂ := he.const_mul (2*r^2)
  have h₃ : Integrable (fun ω => Real.exp (-rate*Y ω)) P := by
    refine (h₁.add h₂).mono' (Real.measurable_exp.comp_aemeasurable
      (aemeasurable_const.mul hi.aemeasurable)).aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact deficit_taylor hr hu hτ (Y ω)
  refine ⟨h₃,?_⟩
  have ht : (∫ ω, Real.exp (-rate*Y ω) ∂P) ≤
      ∫ ω, 1 + -rate*Y ω + 2*r^2*Real.exp (τ*|Y ω|) ∂P :=
    integral_mono h₃ (h₁.add h₂) fun ω => deficit_taylor hr hu hτ (Y ω)
  rw [integral_add h₁ h₂,integral_add (integrable_const _) (hi.const_mul _),integral_const,
    probReal_univ,one_smul,integral_const_mul,integral_const_mul] at ht
  refine ht.trans (le_trans ?_ (Real.add_one_le_exp _))
  linarith only [hb,mul_le_mul_of_nonneg_left hm hp.le,
    mul_le_mul_of_nonneg_left hl (show 0 ≤ 2*r^2 by positivity)]

end TetrominoDeposition.Shells.Selected
