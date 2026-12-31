/-
Le Chen. A uniform exponential bound when the normalized maximum has negative mean. Book,
Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ChoiceExpCentre
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace TetrominoDeposition.Ages.Diagram

universe v

lemma box_exp_moment {k c : ℝ} (hk : 0 < k) (hc : 0 < c) (K : ℝ) :
    ∃ r d : ℝ, 0 < r ∧ 0 < d ∧ ∀ {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {f : Ω → ℝ}, Integrable f P → (∫ ω, f ω ∂P) ≤ -c →
      (∀ z : ℝ, 1 ≤ z → P.real {ω | z < |f ω|} ≤ K*Real.exp (-k*z)) →
      Integrable (fun ω => Real.exp (r*(f ω+c/2))) P ∧
        (∫ ω, Real.exp (r*(f ω+c/2)) ∂P) ≤ Real.exp (-d) := by
  let C := choiceExpConstant k K 2
  let r := min (k/4) ((c/4)/C)
  have hC : 0 < C := choiceExpConstant_pos _ _ _
  have hr : 0 < r := by unfold r; positivity
  have hs : r*C ≤ c/4 := (le_div_iff₀ hC).mp (min_le_right _ _)
  refine ⟨r,r*(c/4),hr,by positivity,?_⟩
  intro Ω _ P _ f hf hm hb
  obtain ⟨hi,he⟩ := choice_exp_moment hf.abs.aemeasurable
    (Eventually.of_forall fun _ => abs_nonneg _) hk hr.le (show r ≤ k/4 from min_le_left _ _) hb 2
  let g (ω : Ω) := |f ω|^2 * Real.exp (r*|f ω|)
  let H (ω : Ω) := 1+r*f ω+r^2*g ω
  have h₀ : Integrable (fun ω => 1+r*f ω) P := (integrable_const _).add (hf.const_mul r)
  have hH : Integrable H P := h₀.add (hi.const_mul _)
  have hle (ω : Ω) : Real.exp (r*f ω) ≤ H ω := by
    unfold H g
    simpa only [abs_mul,abs_of_pos hr,mul_pow,sq_abs,mul_assoc] using
      choice_exp_remainder (r*f ω)
  have hI : Integrable (fun ω => Real.exp (r*f ω)) P := by
    refine hH.mono' (hf.aemeasurable.const_mul r).exp.aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hle ω
  have hu : (∫ ω, Real.exp (r*f ω) ∂P) ≤ Real.exp (-(r*(c/4))-r*(c/2)) := by
    refine (integral_mono hI hH hle).trans (le_trans ?_ (Real.add_one_le_exp _))
    unfold H g
    rw [integral_add h₀ (hi.const_mul _),integral_add (integrable_const _) (hf.const_mul r),
      integral_const,probReal_univ,one_smul,integral_const_mul,integral_const_mul]
    change (∫ ω, |f ω|^2 * Real.exp (r*|f ω|) ∂P) ≤ C at he
    linarith only [mul_le_mul_of_nonneg_left hm hr.le, mul_le_mul_of_nonneg_left hs hr.le,
      mul_le_mul_of_nonneg_left he (sq_nonneg r)]
  simp only [mul_add,Real.exp_add]
  refine ⟨hI.mul_const _,?_⟩
  rw [integral_mul_const]
  refine (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,sub_add_cancel]

end TetrominoDeposition.Ages.Diagram
