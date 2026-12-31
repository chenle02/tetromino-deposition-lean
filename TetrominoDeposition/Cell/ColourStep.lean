/-
Le Chen. Two competing backward searches, in physical units. Book, Chapters 13, 14 and 15. As
credited in Chapter 13, the comparison of competing sources was suggested by the Hexagon preprint on
planar first-passage percolation contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.BoundaryStep

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {Z W : Board} {i j k : ℤ} {e : Bool} {Y V : Pair}

lemma aligned_left (g : Aligned Y V k) (hj : j ≤ nextCut (score Y) k i e) :
    LeftAt (act Y i e) (act V (imageSite k i) e) j := by
  by_cases hl : j ≤ k
  swap
  · exact right_taken g hj (by omega)
  rw [imageSite]
  split
  next h => exact (g.1 _ hl).step (g.1 _ h) _
  next h =>
    by_cases hn : e = true ∧ (j = i-1 ∨ j = i+1)
    · obtain ⟨rfl,hn⟩ := hn
      have hi : i = k+1 := by omega
      have hh : j = k := by omega
      subst i j
      apply keep_left (g.1 _ le_rfl)
      by_contra! hlt
      have ht : nextCut (score Y) k (k+1) true = k-1 := by simp [nextCut,hlt]
      omega
    exact left_still (g.1 _ hl) _ (by omega) (by grind)

lemma aligned_right (g : Aligned Y V k) (hj : nextCut (score Y) k i e < j) :
    RightAt (act Y i e) (act V (imageSite k i) e) j := by
  by_cases hr : k < j
  swap
  · exact left_taken g hj (by omega)
  rw [imageSite]
  split
  next h =>
    by_cases hn : e = true ∧ (j = i-1 ∨ j = i+1)
    · obtain ⟨rfl,hn⟩ := hn
      have hi : i = k := by omega
      have hh : j = k+1 := by omega
      subst i j
      apply keep_right (g.1 _ le_rfl) (g.2 _ (by omega))
      intro he
      have ht : nextCut (score Y) k k true = k+1 := ite_eq_left ⟨rfl,rfl,he⟩
      omega
    exact right_still (g.2 _ hr) _ (by omega) (by grind)
  next h => exact (g.2 _ hr).step (g.2 _ (by omega)) _

lemma Aligned.step (g : Aligned Y V k) (i : ℤ) (e : Bool) :
    Aligned (act Y i e) (act V (imageSite k i) e) (nextCut (score Y) k i e) :=
  ⟨fun _ => aligned_left g,fun _ => aligned_right g⟩

end Competition

end TetrominoDeposition.Cell
