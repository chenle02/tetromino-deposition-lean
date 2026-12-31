/-
Le Chen. Choosing the number of equal pieces for the tail estimates. Book, Chapter 14.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section

open Filter

namespace TetrominoDeposition.Ages.Diagram

variable {θ b ε : ℝ}

lemma fraction_increase (hθ : 0 < θ) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C ≤ (n:ℝ)^θ :=
  ((tendsto_rpow_atTop hθ).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop C)

lemma fraction_decay (hθ : 0 < θ) (hb : 0 < b) (hε : 0 < ε) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C*(n:ℝ)*Real.exp (-b*(n:ℝ)^θ) ≤ ε := by
  have ht := (tendsto_rpow_atTop hθ).comp tendsto_natCast_atTop_atTop
  have he := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero θ⁻¹ b hb).comp ht).const_mul C
  rw [mul_zero] at he
  filter_upwards [he.eventually_le_const hε] with n hn
  simpa only [Function.comp_apply,Real.rpow_rpow_inv (Nat.cast_nonneg n) hθ.ne',mul_assoc] using hn

end TetrominoDeposition.Ages.Diagram
