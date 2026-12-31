/- Le Chen. P:sh-chord, B4. Book, Chapter 20. -/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh.ChordEdge.TwoOutputs

/-- A quadratic test cut down to linear growth. The variable z measures
the error in the separation, relative to a fixed large initial distance. -/
def barrier (A z x : ℝ) : ℝ := min (x^2) (4*A*|x|) - 8*A^2*z^2

lemma barrier_le (A z x : ℝ) : barrier A z x ≤ 4*A*|x| :=
  (sub_le_self _ (by positivity)).trans (min_le_right _ _)

lemma exterior {A z x : ℝ} (hA : 0 < A) (h : 1 ≤ |z| ∨ 2*A ≤ |x|) :
    barrier A z x + 8*A^2 ≤ 8*A*|x| := by
  rcases h with h | h
  · have h1 : 1 ≤ z^2 := by nlinarith [sq_abs z]
    unfold barrier
    linarith only [min_le_right (x^2) (4*A*|x|),mul_nonneg hA.le (abs_nonneg x),
      mul_le_mul_of_nonneg_left h1 (sq_nonneg A)]
  · linarith only [barrier_le A z x,mul_le_mul_of_nonneg_left h hA.le]

/-- In the central region the quadratic part records the second moment
of b, the flat difference. Pay for the approximation c − b in L², and
for the truncation using only the fourth moment of b. -/
lemma barrier_step {A z x : ℝ} (hA : 0 < A) (hx : |x| ≤ 2*A) (b c h : ℝ) :
    barrier A z x + 2*x*c - 16*A^2*z*h +
      (b^2/2 - (c-b)^2 - b^4/A^2 - 8*A^2*h^2) ≤ barrier A (z+h) (x+c) := by
  have h₀ : 0 ≤ b^4/A^2 := by positivity
  have h₁ : b^2/2 - b^4/A^2 ≤ A^2 := by
    rw [sub_le_comm,le_div_iff₀ (by positivity : 0 < A^2)]
    nlinarith only [sq_nonneg (b^2-A^2/4),show 0 ≤ A^4 by positivity]
  have h₂ : x^2 + 2*x*c + A^2 ≤ 4*A*|x+c| ∨ |x+c| ≤ 4*A := by
    by_cases hsmall : |x+c| ≤ 4*A
    · exact Or.inr hsmall
    left
    have hm : x*(x+c) ≤ |x| * |x+c| := by rw [← abs_mul]; exact le_abs_self _
    by_cases hl : A ≤ |x|
    · linarith only [hm, mul_le_mul_of_nonneg_right hx (abs_nonneg (x+c)),
        pow_le_pow_left₀ hA.le hl 2, sq_abs x]
    · linarith only [hm,mul_le_mul_of_nonneg_right (le_of_not_ge hl) (abs_nonneg (x+c)),
        mul_le_mul_of_nonneg_left (le_of_not_ge hsmall) hA.le, sq_nonneg x, sq_nonneg A]
  have h₃ : x^2 + 2*x*c + (b^2/2 - (c-b)^2 - b^4/A^2) ≤ (x+c)^2 := by
    linarith only [sq_nonneg (2*c-b),h₀]
  have h₄ : x^2 + 2*x*c + (b^2/2 - (c-b)^2 - b^4/A^2) ≤ 4*A*|x+c| := by
    rcases h₂ with hl | hl
    · linarith only [hl,h₁,sq_nonneg (c-b)]
    · nlinarith only [h₃, mul_le_mul_of_nonneg_right hl (abs_nonneg (x+c)), sq_abs (x+c)]
  unfold barrier
  linarith only [min_le_left (x^2) (4*A*|x|),le_min h₃ h₄]

end TetrominoDeposition.Sh.ChordEdge.TwoOutputs
