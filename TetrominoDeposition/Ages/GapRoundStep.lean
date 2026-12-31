/-
Le Chen. Keep the current centre until the path exits its interval. Book, Chapter 14.
-/
module

public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ages.Diagram

variable {D : ℝ}

def gapUpdate (D z : ℝ) (i : ℤ) : ℤ :=
  if |z - D*(i:ℝ)| ≤ D then i else round (z/D)

lemma gap_nearest (hD : 0 < D) (z : ℝ) :
    |z - D*(round (z/D):ℝ)| ≤ D/2 := by
  have h := mul_le_mul_of_nonneg_left (abs_sub_round (z/D)) hD.le
  rw [← abs_of_pos hD,← abs_mul,abs_of_pos hD] at h
  rw [mul_sub,mul_div_cancel₀ _ hD.ne'] at h
  exact h.trans_eq (by ring)

/-- Charge changes of index against three times the variation plus
the decrease in the distance from the centre. -/
lemma gap_update (hD : 0 < D) (a b : ℝ) (i : ℤ) :
    let j := gapUpdate D b i
    |b - D*(j:ℝ)| ≤ D ∧
      D * |((j-i : ℤ):ℝ)| + 3 * |b - D*(j:ℝ)| ≤ 3 * |b-a| + 3 * |a-D*(i:ℝ)| := by
  have h := abs_sub_le b a (D*(i:ℝ))
  dsimp only [gapUpdate]
  split
  · next he =>
    refine ⟨he,?_⟩
    rw [sub_self,Int.cast_zero,abs_zero,mul_zero]
    linarith only [h]
  · next he =>
    have ht := gap_nearest hD b
    refine ⟨ht.trans (half_le_self hD.le),?_⟩
    rw [Int.cast_sub,← abs_of_pos hD,← abs_mul,abs_of_pos hD,mul_sub]
    have hh := abs_sub_le (D*(round (b/D):ℝ)) b (D*(i:ℝ))
    rw [abs_sub_comm _ b] at hh
    linarith only [h,ht,hh,not_le.mp he]

def gapGreedy (D : ℝ) (x : ℕ → ℝ) : ℕ → ℤ
  | 0 => 0
  | i+1 => gapUpdate D (x (i+1)) (gapGreedy D x i)

lemma gap_greedy (hD : 0 < D) {x : ℕ → ℝ} (hx : x 0 = 0) (n : ℕ) :
    let y := gapGreedy D x
    |x n - D*(y n:ℝ)| ≤ D ∧
      D * (∑ i ∈ Finset.range n, |((y (i+1)-y i : ℤ):ℝ)|) + 3 * |x n - D*(y n:ℝ)| ≤
        3 * (∑ i ∈ Finset.range n, |x (i+1)-x i|) := by
  let y := gapGreedy D x
  induction n with
  | zero => simp [gapGreedy,hx,hD.le]
  | succ n ih =>
    obtain ⟨ha,hb⟩ := gap_update hD (x n) (x (n+1)) (y n)
    refine ⟨ha,?_⟩
    dsimp only [y] at hb
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    rw [show gapGreedy D x (n+1) = gapUpdate D (x (n+1)) (gapGreedy D x n) from rfl]
    linarith only [hb,ih.2]

end TetrominoDeposition.Ages.Diagram
