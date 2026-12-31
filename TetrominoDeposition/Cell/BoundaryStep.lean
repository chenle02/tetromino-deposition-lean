/-
Le Chen. Two competing backward searches, in physical units. Book, Chapters 13, 14 and 15. As
credited in Chapter 13, the comparison of competing sources was suggested by the Hexagon preprint on
planar first-passage percolation contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.BoundaryOffer

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {Z W : Board} {i j k : ℤ} {e : Bool} {Y V : Pair}

lemma keep_left (hl : LeftAt Y V k) (h : score Y (k+1) ≤ score Y k) :
    LeftAt (act Y (k+1) true) (act V (k+1+1) true) k := by
  rw [hl.score_eq] at h
  have hl' : Y.left (k+1) ≤ Y.left k := (le_max_left _ _).trans h
  have hr' : Y.right (k+1) ≤ Y.left k := (le_max_right _ _).trans h
  have h₁ : k = k+1-1 ∨ k = k+1+1 := by omega
  simp only [LeftAt,act,at_neighbor _ h₁,max_eq_left hl']
  exact ⟨max_le hl.1 hr',hl.2.trans (spread_floor _ _ _ _)⟩

lemma left_taken (g : Aligned Y V k) (h : nextCut (score Y) k i e < j) (hj : j ≤ k) :
    RightAt (act Y i e) (act V (imageSite k i) e) j := by
  unfold nextCut at h
  split_ifs at h with ha hb
  · omega
  · obtain ⟨rfl,rfl,hh⟩ := hb
    have : j = k := by omega
    subst j
    rw [imageSite, ite_eq_right (by omega)]
    exact take_from_right (g.1 _ le_rfl) (g.2 _ (by omega)) hh
  · omega

lemma right_taken (g : Aligned Y V k) (h : j ≤ nextCut (score Y) k i e) (hj : k < j) :
    LeftAt (act Y i e) (act V (imageSite k i) e) j := by
  unfold nextCut at h
  split_ifs at h with ha hb
  · obtain ⟨rfl,hi,_,hh⟩ := ha
    subst i
    have : j = k+1 := by omega
    subst j
    rw [imageSite, ite_eq_left le_rfl]
    exact take_from_left (g.1 _ le_rfl) hh
  · omega
  · omega

end Competition

end TetrominoDeposition.Cell
