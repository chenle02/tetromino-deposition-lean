/-
Le Chen. A common first and second moment allowance from the tail constants. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.TailMomentPower

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Ages.Diagram

def tailMomentConstant (c C : ℝ) : ℝ :=
  max 1 (max (tailFactor c C 1) (tailFactor c C 2))

lemma tailMomentConstant_one (c C : ℝ) : 1 ≤ tailMomentConstant c C := le_max_left _ _

lemma tailMomentConstant_pos (c C : ℝ) : 0 < tailMomentConstant c C :=
  zero_lt_one.trans_le (tailMomentConstant_one c C)

/-- The same constant works for all probability spaces and scales. -/
lemma tail_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ} {B c C : ℝ} (hf : AEMeasurable f P) (hn : ∀ᵐ ω ∂P, 0 ≤ f ω)
    (hc : 0 < c) (hB : 0 < B)
    (ht : ∀ z : ℝ, 1 ≤ z → P.real {ω | z*B < f ω} ≤ C * Real.exp (-c*z)) :
    Integrable f P ∧ Integrable (fun ω => f ω ^ 2) P ∧
      (∫ ω, f ω ∂P) ≤ tailMomentConstant c C * B ∧
      (∫ ω, f ω ^ 2 ∂P) ≤ (tailMomentConstant c C * B)^2 := by
  have h₁ : Integrable f P ∧ (∫ ω, f ω ∂P) ≤ tailFactor c C 1 * B := by
    simpa only [pow_one] using tail_power hf hn hc hB ht 1
  have h₂ := tail_power hf hn hc hB ht 2
  have ha : tailFactor c C 1 ≤ tailMomentConstant c C :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hb : tailFactor c C 2 ≤ tailMomentConstant c C :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨h₁.1, h₂.1, h₁.2.trans (mul_le_mul_of_nonneg_right ha hB.le), h₂.2.trans ?_⟩
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right
    (hb.trans (le_self_pow₀ (tailMomentConstant_one c C) two_ne_zero)) (sq_nonneg B)

end TetrominoDeposition.Ages.Diagram
