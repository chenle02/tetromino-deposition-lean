/-
Le Chen. Variance and the physical scale at fixed fraction. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.FixedVarianceTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical Endgame

namespace FixedVariance

/-- Choose m at the square of a small multiple of the height scale.
Rounding up costs at most another copy of that square. -/
lemma radius_lower {c C B L : ℝ} (hc : 0 < c) (hC : 0 < C) (hb : 0 < B)
    (hlarge : 1 ≤ c / (4*C) * B)
    (h : ∀ m : ℕ, 1 ≤ m → c * Real.sqrt m ≤ m*(C/B) + 2*L) :
    (c * (c / (4*C)) / 4) * B ≤ L := by
  let x := c / (4*C) * B
  let m := ⌈x^2⌉₊
  have hx : 1 ≤ x^2 := one_le_pow₀ hlarge
  have hn : x^2 ≤ (m:ℝ) := Nat.le_ceil _
  have hm : 1 ≤ m := by exact_mod_cast (hx.trans hn)
  have hhi : (m:ℝ) ≤ 2*x^2 := by
    have ht : (m:ℝ) < x^2 + 1 := Nat.ceil_lt_add_one (sq_nonneg _)
    linarith
  have hr : x ≤ Real.sqrt m := by
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (m:ℝ)), Real.sqrt_nonneg (m:ℝ)]
  have he : 2*x^2*(C/B) = c * x / 2 := by
    unfold x
    field_simp
    ring
  have h₁ := mul_le_mul_of_nonneg_right hhi (show 0 ≤ C/B by positivity)
  rw [he] at h₁
  have h₂ := (mul_le_mul_of_nonneg_left hr hc.le).trans (h m hm)
  have he' : (c * (c / (4*C)) / 4) * B = c*x/4 := by unfold x; ring
  rw [he']
  linarith

end FixedVariance

end TetrominoDeposition.Cell
