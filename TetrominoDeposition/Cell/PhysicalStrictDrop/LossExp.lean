/-
Le Chen. Exponential estimates including the exceptional set. Book, Chapter 16
(E:tt-change-cost).
-/
module

public import TetrominoDeposition.Cell.PhysicalStrictDrop.LossPoint

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Cell.PhysicalStrictDrop

/-- A weighted square estimate gives the exception cost as the sum of a
multiple of the second exponential moment and a multiple of its probability. -/
lemma exceptional {a : ℝ} (ha : 0 < a) (x : ℝ) :
    Real.exp x ≤ a * Real.exp (2 * x) + 1 / a := by
  rw [two_mul,Real.exp_add]
  apply le_of_mul_le_mul_left _ ha
  rw [mul_add,mul_one_div_cancel ha.ne']
  linarith only [sq_nonneg (a * Real.exp x - 1),sq_nonneg (a * Real.exp x)]

lemma loss_exp {Ω : Type*} {E : Set Ω} {ω : Ω} {θ ζ p l e L Y H H₂ H₄ X a : ℝ}
    (hθ : 0 < θ) (ha : 0 < a)
    (hc : X ≤ H - (p-l) * (ζ/4) ∨ X ≤ H₂/2 - L/2 ∨
      X ≤ Y + (p+l)*e ∨ ω ∈ E ∧ X ≤ H₄) :
    Real.exp (θ*X) ≤
      Real.exp (-(θ * (p-l) * (ζ/4))) * Real.exp (θ*H) +
      Real.exp (-(θ * L / 2)) * Real.exp (θ/2 * H₂) +
      Real.exp (θ * (p+l) * e) * Real.exp (θ*Y) +
      (a * Real.exp (2*θ * H₄) + (1/a) * E.indicator (fun _ => (1:ℝ)) ω) := by
  have hi : 0 ≤ E.indicator (fun _ => (1:ℝ)) ω :=
    indicator_nonneg (fun _ _ => zero_le_one) _
  have hf {x y u v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
      (h : Real.exp (θ*X) ≤ x ∨ Real.exp (θ*X) ≤ y ∨
        Real.exp (θ*X) ≤ u ∨ Real.exp (θ*X) ≤ v) :
      Real.exp (θ*X) ≤ x + y + u + v := by
    rcases h with h | h | h | h <;> linarith only [hx,hy,hu,hv,h]
  apply hf (by positivity) (by positivity) (by positivity) (by positivity)
  rcases hc with h | h | h | ⟨hω,h⟩
  · left
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left h hθ.le]
  · right; left
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left h hθ.le]
  · right; right; left
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left h hθ.le]
  · right; right; right
    rw [indicator_of_mem hω,mul_one,mul_assoc 2 θ H₄]
    exact le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hθ.le))
      (exceptional ha _)

end TetrominoDeposition.Cell.PhysicalStrictDrop
