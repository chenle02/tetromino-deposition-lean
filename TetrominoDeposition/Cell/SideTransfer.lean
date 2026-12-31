/-
Le Chen. Two competing backward searches, in physical units. Book, Chapters 13, 14 and 15. As
credited in Chapter 13, the comparison of competing sources was suggested by the Hexagon preprint on
planar first-passage percolation contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.SideOrder

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {Z W : Board} {i j k : ℤ} {e : Bool} {Y V : Pair}

lemma LeftAt.step (h : LeftAt Y V j) (hi : LeftAt Y V i) (e : Bool) :
    LeftAt (act Y i e) (act V i e) j := by
  by_cases he : j = i
  · subst j
    simp only [LeftAt,act,at_launch]
    exact ⟨add_le_add hi.1 le_rfl, add_le_add hi.2 le_rfl⟩
  by_cases hn : e = true ∧ (j = i-1 ∨ j = i+1)
  · rcases hn with ⟨rfl,hn⟩
    simp only [LeftAt,act,at_neighbor _ hn]
    exact ⟨max_le_max h.1 hi.1,max_le_max h.2 hi.2⟩
  exact left_still h _ he (by grind)

lemma right_both {a b c d : Value} (h : a = ⊥ ∨ a < b) (g : c = ⊥ ∨ c < d) :
    max a c = ⊥ ∨ max a c < max b d := by
  rcases le_total a c with hle|hle
  · rw [max_eq_right hle]
    exact g.imp_right fun hl => hl.trans_le (le_max_right _ _)
  · rw [max_eq_left hle]
    exact h.imp_right fun hl => hl.trans_le (le_max_left _ _)

lemma RightAt.step (h : RightAt Y V j) (hi : RightAt Y V i) (e : Bool) :
    RightAt (act Y i e) (act V (i+1) e) j := by
  by_cases he : j = i
  · subst j
    simp only [RightAt,act,at_launch]
    refine ⟨?_,add_le_add hi.2 le_rfl⟩
    rcases hi.1 with hb|hlt
    · left
      simp [hb]
    · right
      exact (WithBot.add_lt_add_iff_right (by simp : (1:Value) ≠ ⊥)).mpr hlt
  by_cases hn : e = true ∧ (j = i-1 ∨ j = i+1)
  · rcases hn with ⟨rfl,hn⟩
    have hn' : j+1 = i+1-1 ∨ j+1 = i+1+1 := by omega
    simp only [RightAt,act,at_neighbor _ hn,at_neighbor _ hn']
    exact ⟨right_both h.1 hi.1,max_le_max h.2 hi.2⟩
  exact right_still h _ he (by grind)

end Competition

end TetrominoDeposition.Cell
