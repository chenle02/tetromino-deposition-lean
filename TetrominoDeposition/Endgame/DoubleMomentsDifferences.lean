/-
Le Chen. Summation by parts in the common shift. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.DoubleMomentsGrid

@[expose] public section
noncomputable section

open MeasureTheory Filter Finset

namespace TetrominoDeposition.Endgame.Three

namespace Mesh

variable (g : Mesh)

/-- Multiply a lower orthant test by a coordinate, up to the mesh error. -/
def step (i : Fin 3) (f : Point → ℝ) (z : Point) : ℝ :=
  g.L * f z - g.h * ∑ j ∈ range g.n, f (capAt i (g.grid j) z)

lemma step_bound (i : Fin 3) {f : Point → ℝ} {B : ℝ}
    (hf : ∀ z, |f z| ≤ B) (z : Point) :
    |g.step i f z| ≤ 3 * g.L * B := by
  have hl := g.positive
  have hh := g.pos
  have hs : |∑ j ∈ range g.n, f (capAt i (g.grid j) z)| ≤ (g.n : ℝ) * B := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa using sum_le_sum (s := range g.n) (fun j _ => hf (capAt i (g.grid j) z))
  unfold step
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hl, abs_of_pos hh]
  calc
    _ ≤ g.L * B + g.h * (g.n * B) :=
      add_le_add (mul_le_mul_of_nonneg_left (hf z) hl.le) (mul_le_mul_of_nonneg_left hs hh.le)
    _ = g.L * B + (g.n * g.h) * B := by ring
    _ = _ := by rw [g.span]; ring

/-- Shifting a tightened threshold replaces grid point j by j+1. The sum of
these changes consists of the two boundary terms. -/
lemma step_shift (i : Fin 3) (U : Point → ℝ) (z : Point) :
    g.step i (fun w => U (shift g.h w)) z - g.step i U (shift g.h z) =
    g.h * (U (capAt i (g.grid 0) (shift g.h z)) -
           U (capAt i (g.grid g.n) (shift g.h z))) := by
  let f := fun j => U (capAt i (g.grid j) (shift g.h z))
  have ht := sum_range_sub f g.n
  rw [sum_sub_distrib] at ht
  simp only [step, shift_cap, ← g.next_grid]
  dsimp [f] at ht
  linear_combination -g.h * ht

lemma step_linear (i : Fin 3) (f b : Point → ℝ) (c : ℝ) (z : Point) :
    g.step i (fun w => c * (f w - b w)) z = c * (g.step i f z - g.step i b z) := by
  simp only [step, ← Finset.mul_sum, sum_sub_distrib]
  ring

/-- A potential U gives f as a diagonal difference with a controlled remainder.
One grid operation preserves this form. -/
lemma step_difference (i : Fin 3) {f U : Point → ℝ} {B : ℝ}
    (hu : ∀ z, |U z| ≤ B)
    (hf : ∀ z, |g.L * (f z - (U (shift g.h z) - U z))| ≤ g.h * B)
    (z : Point) :
    |g.L * (g.step i f z - (g.step i U (shift g.h z) - g.step i U z))| ≤
      g.h * (5 * g.L * B) := by
  have hl := g.positive
  have hh := g.pos
  have hs := g.step_bound i hf z
  rw [step_linear, show (fun w => U (shift g.h w) - U w) =
      (fun w => (1 : ℝ) * (U (shift g.h w) - U w)) by simp,
      step_linear, one_mul] at hs
  have hd := g.step_shift i U z
  have ha := (abs_sub _ _).trans (add_le_add
    (hu (capAt i (g.grid 0) (shift g.h z))) (hu (capAt i (g.grid g.n) (shift g.h z))))
  have hb := mul_le_mul_of_nonneg_left ha (mul_pos hl hh).le
  nth_rw 1 [← abs_of_pos (mul_pos hl hh)] at hb
  rw [← abs_mul, abs_le] at hb
  rw [abs_le] at hs ⊢
  constructor
  · linear_combination hs.1 + hb.1 - g.L * hd
  · linear_combination hs.2 + hb.2 + g.L * hd

/-- Sum the differences at high thresholds, where the true moment is independent
of the threshold. The product of the number of steps and their size is 2L. -/
lemma telescope {U : Point → ℝ} {B C m : ℝ} (hu : ∀ z, |U z| ≤ B)
    (hf : ∀ z : Point, (∀ i, g.L ≤ z i) →
      |g.h * m - g.L * (U (shift g.h z) - U z)| ≤ g.h * C) :
    |m| ≤ C + B := by
  let z : ℕ → Point := fun j _ => g.L + j * g.h
  have hh := g.pos
  have hl := g.positive
  have hs (j : ℕ) : shift g.h (z j) = z (j+1) := by
    funext i
    simp [shift, z]
    ring
  have ht (j : ℕ) (_ : j ∈ range g.n) :
      |g.h * m - g.L * (U (z (j+1)) - U (z j))| ≤ g.h * C := by
    rw [← hs]
    exact hf _ fun i => le_add_of_nonneg_right (by positivity)
  have ha := (abs_sum_le_sum_abs _ _).trans (sum_le_sum ht)
  rw [sum_sub_distrib, ← Finset.mul_sum (range g.n) (fun j => U (z (j+1)) - U (z j)) g.L,
    sum_range_sub (fun j => U (z j))] at ha
  simp only [sum_const, card_range, nsmul_eq_mul, ← mul_assoc, g.span] at ha
  have hb := (abs_sub _ _).trans (add_le_add (hu (z g.n)) (hu (z 0)))
  have hc := mul_le_mul_of_nonneg_left hb hl.le
  apply le_of_mul_le_mul_left _ (show 0 < 2*g.L by positivity)
  nth_rw 1 [← abs_of_pos (show 0 < 2*g.L by positivity)]
  rw [← abs_mul]
  nth_rw 1 [← abs_of_pos hl] at hc
  rw [← abs_mul] at hc
  rw [abs_le] at ha hc ⊢
  constructor <;> linarith

end Mesh

end TetrominoDeposition.Endgame.Three
