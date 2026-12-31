/-
Le Chen. Differences of the offer at a finite set of thresholds. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.DoubleMomentsTarget

@[expose] public section
noncomputable section

open MeasureTheory Filter Finset

namespace TetrominoDeposition.Endgame.Three

/-- The grid starts at -L. Its last interval ends at L. -/
structure Mesh where
  L : ℝ
  h : ℝ
  n : ℕ
  large : 1 ≤ L
  pos : 0 < h
  span : (n : ℝ) * h = 2 * L

def shift (h : ℝ) (z : Point) : Point := fun i => z i + h

/-- One additional constraint. The minimum also handles a repeated index. -/
def capAt (i : Fin 3) (r : ℝ) (z : Point) : Point :=
  fun j => if j = i then min (z j) r else z j

lemma shift_cap (h : ℝ) (i : Fin 3) (r : ℝ) (z : Point) :
    shift h (capAt i r z) = capAt i (r+h) (shift h z) := by
  funext j
  simp only [shift, capAt]
  split <;> grind

lemma offer_shift (z x : Point) {h : ℝ} (hh : 0 ≤ h) :
    offer (shift h z) x = max 0 (offer z x - h) := by
  unfold offer shift
  grind

lemma offer_cap (z x : Point) (i : Fin 3) (r : ℝ) :
    offer (capAt i r z) x = max (offer z x) (x i - r) := by
  fin_cases i <;> norm_num [offer, capAt] <;> grind

/-- Length of the part of the diagonal segment on which x is below the thresholds. -/
def ramp (h : ℝ) (z x : Point) : ℝ := h + offer (shift h z) x - offer z x

lemma ramp_eq {h : ℝ} (hh : 0 ≤ h) (z x : Point) :
    ramp h z x = max 0 (h - offer z x) := by
  rw [ramp, offer_shift z x hh]
  grind

lemma ramp_bounds {h : ℝ} (hh : 0 ≤ h) (z x : Point) :
    0 ≤ ramp h z x ∧ ramp h z x ≤ h := by
  rw [ramp_eq hh]
  have ho : 0 ≤ offer z x := le_max_left _ _
  grind

lemma ramp_cap {h : ℝ} (hh : 0 ≤ h) (z x : Point) (i : Fin 3) (r : ℝ) :
    ramp h (capAt i r z) x = min (ramp h z x) (max 0 (r + h - x i)) := by
  rw [ramp_eq hh, ramp_eq hh, offer_cap]
  grind

/-- Sandwich a single cell between two consecutive increments of the positive part.
No exceptional set of endpoints is needed. -/
lemma cell_bounds {a h : ℝ} (ha : 0 ≤ a) (hb : a ≤ h) (u : ℝ) :
    a * (max 0 (u+h) - max 0 u) ≤ h * min a (max 0 (u+h)) ∧
    h * min a (max 0 (u+h)) ≤ a * (max 0 (u+h+h) - max 0 (u+h)) := by
  have hh := ha.trans hb
  by_cases hu : u+h ≤ 0
  · rw [max_eq_left hu, max_eq_left (show u ≤ 0 by linarith), min_eq_right ha]
    simp [mul_nonneg ha (le_max_left (0:ℝ) (u+h+h))]
  rw [max_eq_right (by linarith : 0 ≤ u+h), max_eq_right (by linarith : 0 ≤ u+h+h)]
  constructor
  · rcases le_total a (u+h) with h1|h1
    · rw [min_eq_left h1, mul_comm h]
      exact mul_le_mul_of_nonneg_left (by linarith [le_max_right (0:ℝ) u]) ha
    · rw [min_eq_right h1]
      exact (mul_le_mul_of_nonneg_left (sub_le_self _ (le_max_left 0 u)) ha).trans
        (mul_le_mul_of_nonneg_right hb (by linarith))
  · rw [add_sub_cancel_left, mul_comm a]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) hh

namespace Mesh

variable (g : Mesh)

lemma positive : 0 < g.L := lt_of_lt_of_le zero_lt_one g.large

def grid (j : ℕ) : ℝ := -g.L + (j : ℝ) * g.h

lemma next_grid (j : ℕ) : g.grid (j+1) = g.grid j + g.h := by
  simp only [grid, Nat.cast_add, Nat.cast_one]
  ring

lemma ramp_sum (z x : Point) (i : Fin 3) (hx : |x i| ≤ g.L) :
    |g.h * ∑ j ∈ range g.n, ramp g.h (capAt i (g.grid j) z) x -
      (g.L - x i) * ramp g.h z x| ≤ g.h ^ 2 := by
  let a := ramp g.h z x
  let b := fun j => max 0 (g.grid j - x i)
  have hh := g.pos
  obtain ⟨ha, hb⟩ := ramp_bounds hh.le z x
  have aux (j : ℕ) :
      a * b (j+1) - a * b j ≤ g.h * ramp g.h (capAt i (g.grid j) z) x ∧
      g.h * ramp g.h (capAt i (g.grid j) z) x ≤ a * b (j+1+1) - a * b (j+1) := by
    rw [ramp_cap hh.le, ← mul_sub, ← mul_sub]
    simp only [b, next_grid, add_sub_right_comm (g.grid j) g.h (x i),
      add_sub_right_comm (g.grid j + g.h) g.h (x i)]
    exact cell_bounds ha hb (g.grid j - x i)
  rw [Finset.mul_sum]
  have lo := sum_le_sum (s := range g.n) fun j _ => (aux j).1
  have hi := sum_le_sum (s := range g.n) fun j _ => (aux j).2
  rw [sum_range_sub (fun j => a * b j)] at lo
  rw [sum_range_sub (fun j => a * b (j+1))] at hi
  have bz : b 0 = 0 := by simp [b, grid, max_eq_left (sub_nonpos.mpr (abs_le.mp hx).1)]
  have bn : b g.n = g.L - x i := by
    simp only [b, grid, g.span, show -g.L + 2*g.L = g.L by ring,
      max_eq_right (sub_nonneg.mpr (abs_le.mp hx).2)]
  have bs : b (g.n+1) = g.L - x i + g.h := by
    have : g.grid g.n = g.L := by rw [grid, g.span]; ring
    simp only [b, next_grid, this, add_sub_right_comm]
    exact max_eq_right (by linarith [(abs_le.mp hx).2])
  rw [bz, bn] at lo
  rw [bs] at hi
  have hp := mul_nonneg ha (show 0 ≤ b (0+1) from le_max_left _ _)
  dsimp [a] at lo hi
  rw [abs_le]
  constructor <;> nlinarith

end Mesh

end TetrominoDeposition.Endgame.Three
