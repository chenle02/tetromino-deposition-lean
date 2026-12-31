/-
Le Chen. The equal partition and intervals strictly containing a piece. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.Hypotheses

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

/-- Left edge of one equal piece. -/
def edge (a l : ℝ) (i : ℕ) := a + i*l

variable {a l T β : ℝ} {n : ℕ}

lemma edge_first (a l : ℝ) : edge a l 0 = a := by simp [edge]

lemma edge_last (a l : ℝ) (n : ℕ) : edge a l n = a+n*l := rfl

lemma edge_step (a l : ℝ) (i : ℕ) : edge a l (i+1) = edge a l i + l := by
  unfold edge
  push_cast
  ring

lemma edge_mono (a : ℝ) (hl : 0 ≤ l) : Monotone (edge a l) :=
  fun _ _ h => add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hl) _

lemma edge_range (hl : 0 ≤ l) (hn : n*l = T) (i : Fin n) :
    a ≤ edge a l i ∧ edge a l i + l ≤ a+T := by
  constructor
  · simpa only [edge_first] using edge_mono a hl (Nat.zero_le i.val)
  rw [← edge_step,← hn]
  exact edge_mono a hl i.isLt

lemma edge_meets (hl : 0 < l) (hn : n*l = T) (hb : 2*l < β*T)
    {x z : ℝ} (hx : a ≤ x) (hz : z ≤ a+T) (ht : β*T ≤ z-x) :
    ∃ i : Fin n, x < edge a l i ∧ edge a l i+l < z := by
  let i := ⌊(x-a)/l⌋₊+1
  have h₁ : x < edge a l i := by
    have hm := (div_lt_iff₀ hl).mp (Nat.lt_floor_add_one ((x-a)/l))
    unfold edge i
    push_cast
    linarith
  have h₂ : edge a l i+l < z := by
    have hm := (le_div_iff₀ hl).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hx) hl.le))
    unfold edge i
    push_cast
    linarith
  have hi : i < n := by
    by_contra! h
    have h' := edge_mono a hl.le h
    rw [edge_last,hn] at h'
    linarith
  exact ⟨⟨i,hi⟩,h₁,h₂⟩

end TetrominoDeposition.Shells.Interior
