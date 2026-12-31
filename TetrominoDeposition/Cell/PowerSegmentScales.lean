/-
Le Chen. L:power-segment, the scales of the profile tests (Chapter 15): a box of the earlier
time inside a box of the output time, the exponent of a level whose scale rounds to R, and the
number of such levels.
-/
module

public import TetrominoDeposition.Cell.LocalTests

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Cell

open Graphical SpatialTest

namespace Traced

/-- A box that ends r units before t lies in a longer and wider box at t. -/
lemma box_shift {t r l l' : Time} {i j : ℤ} {R R' : ℝ} (hl : l + r ≤ l')
    (hR : |(j:ℝ) - i| + R ≤ R') (p : Tag) : box (t-r) l j R p ⊆ box t l' i R' p := by
  rintro v ⟨h₁, h₂⟩
  refine ⟨?_, ?_, h₂.2.trans tsub_le_self⟩
  · have := abs_sub_le (p.1:ℝ) j i
    linarith
  · refine lt_of_le_of_lt ?_ h₂.1
    rw [tsub_tsub]
    exact tsub_le_tsub_left ((add_comm r l).le.trans hl) t

/-- The exponent at a level of scale S = m A^j that rounds to R: it keeps the
whole first scale, and the power 1 − om of R. -/
lemma level_exponent {m A om ε r R : ℝ} {j : ℕ} (hm : 1 ≤ m) (hx : ε * r / 2 ≤ m)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hA : 1 < A) (hom : 0 < om) (hom1 : om < 1) (hR : 0 < R)
    (hS : ε / 2 * R ≤ m * A^j) :
    ε / 4 * (r + R^(1 - om)) ≤ m * A^j * A^(-((j:ℝ) * om)) := by
  have hA0 : 0 < A := by linarith
  have ha : 1 ≤ A^j := one_le_pow₀ hA.le
  have ha0 : 0 < A^j := by positivity
  have e : A^(-((j:ℝ) * om)) = (A^j)^(-om) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA0.le]
    congr 1; ring
  rw [e]
  have hp : 0 < (A^j)^(-om) := Real.rpow_pos_of_pos ha0 _
  have e₁ : A^j * (A^j)^(-om) = (A^j)^(1 - om) := by
    rw [sub_eq_add_neg, Real.rpow_add ha0, Real.rpow_one]
  -- the first scale
  have h₁ : ε * r / 2 ≤ m * A^j * (A^j)^(-om) := by
    have : 1 ≤ (A^j)^(1 - om) := Real.one_le_rpow ha (by linarith)
    rw [mul_assoc, e₁]
    nlinarith
  -- the rounded scale
  have hS0 : 0 < m * A^j := by positivity
  have hle : A^j ≤ m * A^j := by nlinarith
  have h₂ : (m * A^j)^(-om) ≤ (A^j)^(-om) :=
    Real.rpow_le_rpow_of_nonpos ha0 hle (by linarith)
  have h₃ : (m * A^j)^(1 - om) ≤ m * A^j * (A^j)^(-om) := by
    have : (m * A^j)^(1 - om) = m * A^j * (m * A^j)^(-om) := by
      rw [sub_eq_add_neg, Real.rpow_add hS0, Real.rpow_one]
    rw [this]
    exact mul_le_mul_of_nonneg_left h₂ hS0.le
  have h₄ : (ε / 2 * R)^(1 - om) ≤ (m * A^j)^(1 - om) :=
    Real.rpow_le_rpow (by positivity) hS (by linarith)
  have h₅ : ε / 2 * R^(1 - om) ≤ (ε / 2 * R)^(1 - om) := by
    rw [Real.mul_rpow (by positivity) hR.le]
    have : ε / 2 ≤ (ε / 2)^(1 - om) := by
      have := Real.rpow_le_rpow_of_exponent_ge (by positivity : 0 < ε / 2) (by linarith)
        (by linarith : 1 - om ≤ 1)
      rwa [Real.rpow_one] at this
    exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hR.le _)
  have h₆ : ε / 2 * R^(1 - om) ≤ m * A^j * (A^j)^(-om) := h₅.trans (h₄.trans h₃)
  linarith

/-- A level whose scale is at most R has index at most R / (A − 1). -/
lemma level_count {m A R : ℝ} {j : ℕ} (hm : 1 ≤ m) (hA : 1 < A) (hS : m * A^j ≤ R) :
    (j:ℝ) ≤ R / (A - 1) := by
  have hb := one_add_mul_le_pow (a := A - 1) (by linarith) j
  rw [add_sub_cancel] at hb
  have ha0 : 0 < A^j := by positivity
  have : A^j ≤ m * A^j := by nlinarith
  rw [le_div_iff₀ (by linarith)]
  linarith

end Traced

end TetrominoDeposition.Cell
