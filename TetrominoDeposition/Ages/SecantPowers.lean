/-
Le Chen. The common exponent and coefficient in the secant estimate. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.SecantLevels
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ages.Diagram

variable {D γ A q r b R P : ℝ}

def secantFactor (D γ : ℝ) := ((1/(8*D))^γ⁻¹)^2 / 8

lemma secantFactor_pos (hD : 0 < D) (γ : ℝ) : 0 < secantFactor D γ := by
  unfold secantFactor
  positivity

lemma secant_factor (hD : 0 < D) (hr : 0 < r) (γ : ℝ) :
    let L := (r/(8*D))^γ⁻¹
    secantFactor D γ * r^(1+2/γ) = L * (r/8 * L) := by
  dsimp only [secantFactor]
  rw [show 2/γ = γ⁻¹+γ⁻¹ by ring,Real.rpow_add hr,Real.rpow_one,Real.rpow_add hr,
    show r/(8*D) = r*(1/(8*D)) by ring,Real.mul_rpow hr.le (by positivity)]
  ring

/-- Since b is at most one the larger of the two exponents works
simultaneously for the b and dyadic factors. -/
lemma secant_powers (hA : 0 < A) (hb : b ∈ Ioc (0:ℝ) 1) (hR : R ≤ P)
    (hq : (q-1)*R ≤ P) (j : ℕ) :
    A^R * b^P * (2:ℝ)^(-P*j) ≤ (secantLevel (A*b^(q-1)) j)^R := by
  have hb₀ := hb.1
  have hp := Real.rpow_pos_of_pos hb₀ (q-1)
  rw [secantLevel,Real.mul_rpow (mul_pos hA hp).le (by positivity),
    Real.mul_rpow hA.le hp.le,← Real.rpow_mul hb.1.le,← Real.rpow_mul two_pos.le]
  refine mul_le_mul (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hb.1 hb.2 hq) (by positivity))
    (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) (by positivity) (by positivity)
  rw [neg_mul,neg_mul,mul_comm (j:ℝ)]
  exact neg_le_neg (mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg _))

lemma secant_constant (hA : 0 < A) (hD : 0 < D) (hγ : 0 < γ) (q : ℝ) :
    ∃ P k : ℝ, 1 ≤ P ∧ 0 < k ∧ ∀ b ∈ Ioc (0:ℝ) 1, ∀ j : ℕ,
      let r := secantLevel (A*b^(q-1)) j
      let L := (r/(8*D))^γ⁻¹
      k * b^P * (2:ℝ)^(-P*j) ≤ L * (r/8 * L) := by
  let R := 1+2/γ
  have hR : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  have hf := secantFactor_pos hD γ
  refine ⟨max 1 (q-1) * R,secantFactor D γ * A^R,one_le_mul_of_one_le_of_one_le
    (le_max_left _ _) hR,mul_pos hf (Real.rpow_pos_of_pos hA _),fun b hb j => ?_⟩
  have hr := (secantLevel_mem (mul_pos hA (Real.rpow_pos_of_pos hb.1 (q-1))) j).1
  have hn := zero_le_one.trans hR
  have ht := secant_powers hA hb (le_mul_of_one_le_left hn (le_max_left 1 (q-1)))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hn) j
  refine le_trans ?_ (secant_factor hD hr γ).le
  rw [mul_assoc (secantFactor D γ),mul_assoc (secantFactor D γ)]
  exact mul_le_mul_of_nonneg_left ht hf.le

end TetrominoDeposition.Ages.Diagram
