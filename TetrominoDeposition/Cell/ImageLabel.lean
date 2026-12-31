/-
Le Chen. Two competing backward searches, in physical units. Book, Chapters 13, 14 and 15. As
credited in Chapter 13, the comparison of competing sources was suggested by the Hexagon preprint on
planar first-passage percolation contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.CompetitionTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {Z W : Board} {i j k : ℤ} {e : Bool} {Y V : Pair}

def preimage (k j : ℤ) : Option ℤ :=
  if j ≤ k then some j else if j = k+1 then none else some (j-1)

lemma assign_bij (k : ℤ) : Bijective (assign k) := by
  have hl : LeftInverse (preimage k) (assign k) := by
    rintro (_ | i)
    · simp [assign, preimage]
    · by_cases h : i ≤ k
      · simp [assign, imageSite, preimage, h]
      · have h₁ : ¬ i+1 ≤ k := by omega
        have h₂ : i+1 ≠ k+1 := by omega
        simp [assign, imageSite, preimage, h, h₁, h₂]
  have hr : RightInverse (preimage k) (assign k) := by
    intro j
    unfold preimage
    split_ifs with h ht
    · simp [assign, imageSite, h]
    · exact ht.symm
    · have h₁ : ¬ j-1 ≤ k := by omega
      simp [assign, imageSite, h₁]
  exact ⟨hl.injective,hr.surjective⟩

lemma insert_left (Z : Board) (q : Value) (h : j ≤ k) : insertValue Z k q j = Z j :=
  ite_eq_left h

@[simp] lemma insert_mid (Z : Board) (q : Value) (k : ℤ) :
    insertValue Z k q (k+1) = q := by simp [insertValue]

lemma insert_right (Z : Board) (q : Value) (h : k+1 < j) :
    insertValue Z k q j = Z (j-1) := by
  rw [insertValue, ite_eq_right (by omega), ite_eq_right (by omega)]

lemma insert_image (Z : Board) (q : Value) (k j : ℤ) :
    insertValue Z k q (imageSite k j) = Z j := by
  unfold imageSite
  split
  · exact insert_left _ _ ‹_›
  · rw [insert_right _ _ (by omega), add_sub_cancel_right]

lemma image_ne (k j : ℤ) : imageSite k j ≠ k+1 := by
  unfold imageSite
  split <;> omega

lemma image_inj (k : ℤ) : Injective (imageSite k) := by
  intro i j h
  apply Option.some.inj
  apply (assign_bij k).1
  exact h

end Competition

end TetrominoDeposition.Cell
