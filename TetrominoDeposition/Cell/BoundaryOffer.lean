/-
Le Chen. Two competing backward searches, in physical units. Book, Chapters 13, 14 and 15. As
credited in Chapter 13, the comparison of competing sources was suggested by the Hexagon preprint on
planar first-passage percolation contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.SideTransfer

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {Z W : Board} {i j k : ℤ} {e : Bool} {Y V : Pair}

/-- The left source takes an adjacent column on equality, provided
the sender has a finite score. -/
lemma take_from_left (hl : LeftAt Y V k)
    (h : score Y (k+1) ≤ score Y k) :
    LeftAt (act Y k true) (act V k true) (k+1) := by
  rw [hl.score_eq] at h
  have hl' : Y.left (k+1) ≤ Y.left k := (le_max_left _ _).trans h
  have hr' : Y.right (k+1) ≤ Y.left k := (le_max_right _ _).trans h
  simp only [LeftAt,act,at_neighbor _ (show k+1 = k-1 ∨ k+1 = k+1 from Or.inr rfl),
    max_eq_right hl']
  exact ⟨max_le hr' hl.1,hl.2.trans (le_max_right _ _)⟩

lemma keep_right (hl : LeftAt Y V k) (hr : RightAt Y V (k+1))
    (h : ¬(score Y k ≠ ⊥ ∧ score Y (k+1) ≤ score Y k)) :
    RightAt (act Y k true) (act V k true) (k+1) := by
  rw [hl.score_eq,hr.score_eq] at h
  have hlt : Y.left k = ⊥ ∨ Y.left k < Y.right (k+1) :=
    or_iff_not_imp_left.mpr fun hn => lt_of_not_ge fun hg => h ⟨hn,hg⟩
  have he : Y.right k ≤ Y.right (k+1) :=
    hl.1.trans (hlt.elim (fun e => le_trans (le_of_eq e) bot_le) le_of_lt)
  simp only [RightAt,act,at_neighbor _ (show k+1 = k-1 ∨ k+1 = k+1 from Or.inr rfl),
    max_eq_left he]
  refine ⟨?_, hr.2.trans (spread_floor _ _ _ _)⟩
  simpa using right_both hr.1 hlt

lemma take_from_right (hl : LeftAt Y V k) (hr : RightAt Y V (k+1))
    (h : score Y k < score Y (k+1)) :
    RightAt (act Y (k+1) true) (act V (k+1+1) true) k := by
  rw [hl.score_eq,hr.score_eq] at h
  have hlt := hr.lt (bot_le.trans_lt h).ne'
  have h₁ : k = k+1-1 ∨ k = k+1+1 := by omega
  have h₂ : k+1 = k+1+1-1 ∨ k+1 = k+1+1+1 := by omega
  simp only [RightAt,act,at_neighbor _ h₁,at_neighbor _ h₂,
    max_eq_right (hl.1.trans h.le)]
  exact ⟨Or.inr (max_lt h hlt),hr.2.trans (le_max_right _ _)⟩

end Competition

end TetrominoDeposition.Cell
