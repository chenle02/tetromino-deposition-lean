/-
Le Chen. Read the last letter and the prefix immediately preceding it. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.Lift.Target
public import TetrominoDeposition.Ring.ColourCount

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Lift

open Graphical

variable {M : ℕ} [NeZero M] {n : Counts} {b : Cell.Bits} {T u s : Time}

/-- One cut valid for all M clocks, also valid on any initial subinterval
of the representatives. -/
structure Cut (M : ℕ) [NeZero M] (n : Counts) (T u s : Time) : Prop where
  lt : s < u
  le : u ≤ T
  before : ∀ i : ZMod M, n i.val s = leftLim (n i.val) u
  after : ∀ i : ZMod M, n i.val u = n i.val T

lemma last_cut (hn : regular n) (ht : 0 < total (sites M n) T) :
    ∃ u s, Cut M n T u s ∧ ∃ i : ZMod M, ring n i.val u := by
  obtain ⟨u,i,hu,hi,ha⟩ := last_jump hn ht
  obtain ⟨s,hs,hb⟩ := earlier_vector M hn hi.1
  refine ⟨u,s,⟨hs,hu,?_,ha⟩,i,hi⟩
  intro j
  exact (hb j).trans (Cell.open_read (hn j.val).1 (hn j.val).2.1 _)

lemma Cut.prior_eq (h : Cut M n T u s) (hn : regular n) :
    prior (sites M n) u = total (sites M n) s := by
  apply Finset.sum_congr rfl
  intro i _
  exact (Cell.open_read (hn i.val).1 (hn i.val).2.1 _).trans (h.before i).symm

lemma Cut.total_eq (h : Cut M n T u s) (hn : regular n) {i : ZMod M} (hi : ring n i.val u) :
    total (sites M n) T = total (sites M n) s + 1 := by
  rw [← h.prior_eq hn, ← total_jump (i:=i) hn hi]
  exact Finset.sum_congr rfl fun j _ => (h.after j).symm

lemma Cut.letter_eq (h : Cut M n T u s) (hn : regular n) {i : ZMod M} (hi : ring n i.val u)
    (b : Cell.Bits) :
    letter M n b (total (sites M n) s) = (i, Cell.cell (b (i.val,leftLim (n i.val) u))) := by
  rw [← h.prior_eq hn]
  simp only [letter, colour_at (i:=i) hn hi]

lemma Cut.word_eq (h : Cut M n T u s) (hn : regular n) {i : ZMod M} (hi : ring n i.val u)
    (b : Cell.Bits) :
    word M n b T = word M n b s ++ [(i, Cell.cell (b (i.val,leftLim (n i.val) u)))] := by
  simp only [word,h.total_eq hn hi,List.range_succ,List.map_append,List.map_singleton,
    h.letter_eq hn hi]

lemma word_cells (M : ℕ) [NeZero M] (n : Counts) (b : Cell.Bits) (T : Time) :
    ∀ a ∈ word M n b T, isCell a.2 := by
  intro a ha
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp ha
  exact ⟨_,rfl⟩

end TetrominoDeposition.Ring.Lift
