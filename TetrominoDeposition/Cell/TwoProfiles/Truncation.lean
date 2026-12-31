/-
Le Chen. The cost of a rare event for a square integrable variable. Book, Chapter 15
(Cauchy–Schwarz on both sides).
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Cell.TwoProfiles

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

lemma abs_le_amgm (a : ℝ) {l : ℝ} (hl : 0 < l) : |a| ≤ (l * a ^ 2 + 1 / l) / 2 := by
  have h := sq_nonneg (l * |a| - 1)
  have ha : |a| ^ 2 = a ^ 2 := sq_abs a
  rw [show (l * a ^ 2 + 1 / l) / 2 = (l ^ 2 * a ^ 2 + 1) / (2 * l) by field_simp]
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- On an event E of small mass, E-restricted first moments of f are
controlled by the second moment: for every l > 0,
∫_E |f| ≤ (l ∫ f² + μ(E)/l)/2. With l = √(μ(E)/∫f²) this is Cauchy–Schwarz. -/
lemma setIntegral_abs_le [IsFiniteMeasure μ] {f : α → ℝ} {E : Set α}
    (hf : Integrable f μ) (hf2 : Integrable (fun a => f a ^ 2) μ)
    {l : ℝ} (hl : 0 < l) :
    (∫ a in E, |f a| ∂μ) ≤ (l * (∫ a, f a ^ 2 ∂μ) + μ.real E / l) / 2 := by
  have hg : Integrable (fun a => (l * f a ^ 2 + 1 / l) / 2) μ :=
    ((hf2.const_mul l).add (integrable_const _)).div_const 2
  have h1 : (∫ a in E, |f a| ∂μ) ≤ ∫ a in E, (l * f a ^ 2 + 1 / l) / 2 ∂μ :=
    setIntegral_mono hf.abs.integrableOn hg.integrableOn fun a => abs_le_amgm (f a) hl
  have h2 : (∫ a in E, (l * f a ^ 2 + 1 / l) / 2 ∂μ) =
      (l * (∫ a in E, f a ^ 2 ∂μ) + μ.real E / l) / 2 := by
    rw [integral_div, integral_add ((hf2.const_mul l).integrableOn) (integrable_const _),
      integral_const_mul, setIntegral_const, smul_eq_mul]
    congr 1; field_simp
  have h3 : (∫ a in E, f a ^ 2 ∂μ) ≤ ∫ a, f a ^ 2 ∂μ :=
    setIntegral_le_integral hf2 (Filter.Eventually.of_forall fun a => sq_nonneg (f a))
  rw [h2] at h1
  have : l * (∫ a in E, f a ^ 2 ∂μ) ≤ l * ∫ a, f a ^ 2 ∂μ := mul_le_mul_of_nonneg_left h3 hl.le
  linarith

end TetrominoDeposition.Cell.TwoProfiles
