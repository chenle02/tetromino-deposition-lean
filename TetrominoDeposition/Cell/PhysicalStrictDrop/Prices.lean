/-
Le Chen. Finite choices of displacement price and error tolerances. Book, Chapter 16
(E:tt-change-cost).
-/
module

public import TetrominoDeposition.Cell.PhysicalConfinement.Cutoff

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Cell.PhysicalStrictDrop

open PhysicalConfinement

/-- The free-end estimate has a constant C fixed before both prices. -/
lemma choose_price {θ δ ζ C l : ℝ} (ht : 0 < θ) (hd : 0 < δ) (hz : 0 < ζ)
    (hl : 0 < l) :
    ∃ p : ℝ, 1 < p ∧ l < p ∧ Real.exp (-(θ * (p-l) * (ζ/4))) * C ≤ δ/8 := by
  obtain ⟨A,hA,h⟩ := small_tail (C := C) (show 0 < θ * (ζ/4) by positivity)
    (show 0 < δ/8 by positivity)
  refine ⟨A+l, by linarith, by linarith, ?_⟩
  rw [add_sub_cancel_right, mul_right_comm θ A, mul_comm _ C]
  exact h

/-- Fix the loss threshold L, excess e and failure probability ε before
selecting the late age. The two terms on the exception cost δ/16 each. -/
lemma choose_tolerance {θ δ p l C₂ C₄ : ℝ} (ht : 0 < θ) (hd : 0 < δ) (hd' : δ < 1)
    (hp : 0 < p) (hl : 0 < l) (hc₄ : 0 < C₄) :
    ∃ L e ε a : ℝ, 0 < L ∧ 0 < e ∧ 0 < ε ∧ 0 < a ∧
      Real.exp (-(θ * L / 2)) * C₂ ≤ δ/8 ∧
      Real.exp (θ * (p+l) * e) * (1-δ) ≤ 1-δ + δ/8 ∧
      a * C₄ + (1/a) * ε ≤ δ/8 := by
  obtain ⟨L,hL,h⟩ := small_tail (C := C₂) (show 0 < θ/2 by positivity)
    (show 0 < δ/8 by positivity)
  have h₁ : 0 < 1-δ := sub_pos.mpr hd'
  let ρ := (1-δ + δ/8) / (1-δ)
  have hρ : 1 < ρ := (one_lt_div h₁).mpr (by linarith)
  let a := (δ/16) / C₄
  have ha : 0 < a := by unfold a; positivity
  have hθ : 0 < θ * (p+l) := by positivity
  refine ⟨L, Real.log ρ / (θ * (p+l)), a*(δ/16), a,
    zero_lt_one.trans_le hL, div_pos (Real.log_pos hρ) hθ, by positivity, ha, ?_, ?_, ?_⟩
  · rw [mul_comm _ C₂, ← div_mul_eq_mul_div]
    exact h
  · rw [mul_div_cancel₀ _ hθ.ne', Real.exp_log (zero_lt_one.trans hρ)]
    exact (div_mul_cancel₀ _ h₁.ne').le
  · have haC : a * C₄ = δ/16 := div_mul_cancel₀ _ hc₄.ne'
    rw [haC, ← mul_assoc, div_mul_cancel₀ _ ha.ne']
    linarith

end TetrominoDeposition.Cell.PhysicalStrictDrop
