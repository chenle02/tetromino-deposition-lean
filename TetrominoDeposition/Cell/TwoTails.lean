/-
Le Chen. Centred exponential moments and tails at a fixed sticky fraction. Book, Chapters 4
and 14. Time and tilt are physical throughout.
-/
module

public import TetrominoDeposition.Cell.TailParameter
public import Mathlib.Probability.Moments.Basic

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {A : Finset ℤ} {F : Profile ℝ → ℝ} {u U θ D a t r : ℝ} {z : ℤ}

lemma two_tails {X : Ω → ℝ} (hd : 1 ≤ D) (ht : 0 ≤ t) (hr : 0 ≤ r)
    (hm : ∀ θ : ℝ, |θ| ≤ 1/(2*D) → Integrable (fun ω => Real.exp (θ * X ω)) P ∧
      (∫ ω, Real.exp (θ * X ω) ∂P) ≤ Real.exp (D^2 * θ^2 * t)) :
    P.real {ω | r ≤ |X ω|} ≤ 2 * Real.exp (-(min (r^2/(1+t)) r)/(4*D^2)) := by
  obtain ⟨β,hb,hi,he⟩ := tail_parameter hd ht hr
  obtain ⟨hi₁,hm₁⟩ := hm β (by rwa [abs_of_nonneg hb])
  obtain ⟨hi₂,hm₂⟩ := hm (-β) (by rwa [abs_neg,abs_of_nonneg hb])
  have h₁ := (measure_ge_le_exp_mul_mgf r hb hi₁).trans
    (mul_le_mul_of_nonneg_left hm₁ (Real.exp_pos _).le)
  have h₂ := (measure_le_le_exp_mul_mgf (-r) (neg_nonpos.mpr hb) hi₂).trans
    (mul_le_mul_of_nonneg_left hm₂ (Real.exp_pos _).le)
  rw [← Real.exp_add] at h₁
  rw [neg_neg,mul_neg,← neg_mul,neg_sq,← Real.exp_add] at h₂
  have heq : {ω | r ≤ |X ω|} = {ω | r ≤ X ω} ∪ {ω | X ω ≤ -r} := by
    ext ω
    simp only [mem_ofPred_eq,mem_union,le_abs]
    exact or_congr Iff.rfl (by constructor <;> intro h <;> linarith only [h])
  rw [heq,two_mul]
  exact (measureReal_union_le _ _).trans (add_le_add
    (h₁.trans (Real.exp_le_exp.mpr he)) (h₂.trans (Real.exp_le_exp.mpr he)))

end TetrominoDeposition.Cell
