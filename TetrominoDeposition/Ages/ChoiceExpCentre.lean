/-
Le Chen. The linear term cancels for a centred displacement. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ChoiceExpMoment
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace TetrominoDeposition.Ages.Diagram

lemma choice_exp_remainder (x : ℝ) :
    Real.exp x ≤ 1+x+x^2 * Real.exp |x| := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at h
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    linarith only [h,mul_le_mul_of_nonneg_left h hx]
  have hb := mul_le_mul_of_nonpos_left (Real.add_one_le_exp x) hx
  have hc := le_mul_of_one_le_right (sq_nonneg x) (Real.one_le_exp (abs_nonneg x))
  linarith only [h,hb,hc]

lemma choice_exp_centre {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} {k K t : ℝ}
    (hf : Integrable f P) (hm : (∫ ω, f ω ∂P) = 0)
    (hk : 0 < k) (ht : 0 ≤ t) (hu : t ≤ k/4)
    (hb : ∀ z : ℝ, 1 ≤ z → P.real {ω | z < |f ω|} ≤ K * Real.exp (-k*z)) :
    Integrable (fun ω => Real.exp (t*f ω)) P ∧
    (∫ ω, Real.exp (t*f ω) ∂P) ≤ Real.exp (t^2 * choiceExpConstant k K 2) := by
  obtain ⟨hi,he⟩ := choice_exp_moment hf.abs.aemeasurable
    (Eventually.of_forall fun _ => abs_nonneg _) hk ht hu hb 2
  let g (ω : Ω) := |f ω|^2 * Real.exp (t*|f ω|)
  let H (ω : Ω) := 1+t*f ω+t^2*g ω
  have h₀ : Integrable (fun ω => 1+t*f ω) P := (integrable_const _).add (hf.const_mul t)
  have hH : Integrable H P := h₀.add (hi.const_mul _)
  have hle (ω : Ω) : Real.exp (t*f ω) ≤ H ω := by
    unfold H g
    simpa only [abs_mul,abs_of_nonneg ht,mul_pow,sq_abs,mul_assoc] using
      choice_exp_remainder (t*f ω)
  have hI : Integrable (fun ω => Real.exp (t*f ω)) P := by
    refine hH.mono' (hf.aemeasurable.const_mul t).exp.aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hle ω
  refine ⟨hI,(integral_mono hI hH hle).trans ?_⟩
  unfold H g
  rw [integral_add h₀ (hi.const_mul _),integral_add (integrable_const _) (hf.const_mul t),
    integral_const,probReal_univ,one_smul,integral_const_mul,integral_const_mul,hm,mul_zero,
    add_zero,add_comm]
  exact (add_le_add_left (mul_le_mul_of_nonneg_left he (sq_nonneg t)) _).trans
    (Real.add_one_le_exp _)

end TetrominoDeposition.Ages.Diagram
