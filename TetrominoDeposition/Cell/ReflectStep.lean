/-
Le Chen. The single cell on the line, score and height, reflection, and tilt. Book, Chapters 1
and 4.
-/
module

public import TetrominoDeposition.Cell.OneCellLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {b : Bits} {s t : Time} {x y i j q : ℤ}
  {w : Set Time} {cs : List ℤ} {u : ℝ} {side : EndFixed}

lemma reflectCounts_twice (n : Counts) : reflectCounts (reflectCounts n) = n := by
  funext x
  simp [reflectCounts]

lemma reflectBits_twice (b : Bits) : reflectBits (reflectBits b) = b := by
  funext p
  simp [reflectBits]

lemma reflect_cover (n : Counts) (b : Bits) (x : ℤ) (t : Time) :
    cover (reflectCounts n) (marks (reflectBits b)) (-x) t ↔ cover n (marks b) x t := by
  rw [cover_iff,cover_iff]
  simp only [ring,reflectCounts,neg_neg]

lemma reflect_fire {g : Mark} (hf : fires n (marks b) i t g) :
    fires (reflectCounts n) (marks (reflectBits b)) (-i) t g := by
  simpa only [fires,ring,reflectCounts,marks,reflectBits,neg_neg] using hf

lemma reflect_offsets (e : Bool) (hj : j ∈ readers (cell e)) :
    -j ∈ readers (cell e) ∧ weight (cell e) 0 (-j) = weight (cell e) 0 j := by
  obtain ⟨_,hr,hw⟩ := cell_data e
  have h : -j ∈ readers (cell e) := by
    cases e <;> simp [hr] at hj ⊢ <;> omega
  exact ⟨h,by simp only [hw _ h,hw _ hj,neg_eq_zero]⟩

end TetrominoDeposition.Cell
