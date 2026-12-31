/-
Le Chen. Consequences of the fixed-score exponential moment. Book, Chapters 15 and 16.
-/
module

public import TetrominoDeposition.Shells.Selected.DeficitLinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → ℝ} {a B C y τ : ℝ}

omit [IsProbabilityMeasure P] in
lemma deficit_major (ha : 0 ≤ a) (hu : a ≤ τ/B)
    (he : Integrable (fun ω => Real.exp (τ*|X ω-y|/B)) P)
    (hb : (∫ ω, Real.exp (τ*|X ω-y|/B) ∂P) ≤ C) :
    mgf (fun ω => X ω - y) P a ≤ C := by
  refine le_trans ?_ hb
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => (Real.exp_pos _).le) he ?_
  filter_upwards with ω
  rw [Real.exp_le_exp,mul_div_right_comm]
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) ha).trans
    (mul_le_mul_of_nonneg_right hu (abs_nonneg _))

lemma deficit_upper (hi : Integrable X P) (hB : 0 < B) (hτ : 0 < τ)
    (he : Integrable (fun ω => Real.exp (τ*|X ω-y|/B)) P)
    (hb : (∫ ω, Real.exp (τ*|X ω-y|/B) ∂P) ≤ C) :
    y - (∫ ω, X ω ∂P) ≤ C/τ*B := by
  have hx : Integrable (fun ω => y-X ω) P := (integrable_const _).sub hi
  have h : (∫ ω, τ*(y-X ω)/B ∂P) ≤ C := by
    refine (integral_mono ((hx.const_mul _).div_const _) he fun ω => ?_).trans hb
    have hm : y-X ω ≤ |X ω-y| := by rw [abs_sub_comm]; exact le_abs_self _
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm hτ.le) hB.le).trans ?_
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  rw [integral_div,integral_const_mul,integral_sub (integrable_const _) hi,
    integral_const,probReal_univ,one_smul,div_le_iff₀ hB] at h
  rw [div_mul_eq_mul_div,le_div_iff₀ hτ,mul_comm _ τ]
  exact h

end TetrominoDeposition.Shells.Selected
