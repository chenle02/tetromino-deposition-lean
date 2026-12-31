/-
Le Chen. Two competing backward searches, in physical units. Book, Chapters 13, 14 and 15. As
credited in Chapter 13, the comparison of competing sources was suggested by the Hexagon preprint
on planar first-passage percolation contributed by Scott Armstrong. We compare two starting points
by varying the amount added to one score. This idea comes from Two sources and the fluctuation
scale in planar first-passage percolation, a manuscript of the FPP-fluctuations
project.
-/
module

public import TetrominoDeposition.Cell.ColourStep

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {Z W : Board} {i j k : ℤ} {e : Bool} {Y V : Pair}

lemma aligned_start (n : ℤ) (hn : 1 ≤ n) (a : ℝ) :
    Aligned (start n a) (start (n+1) a) 0 := by
  constructor
  · intro j hj
    have he : j ≠ n := by omega
    simp [LeftAt,start,he]
  · intro j hj
    have he : j ≠ 0 := by omega
    simp [RightAt,start,he]

lemma aligned_send (p : Race) (h : Aligned p.original p.enlarged p.cut) (z : Launch) :
    Aligned (send p z).original (send p z).enlarged (send p z).cut := by
  rcases z with ⟨_|i,e⟩
  · exact h.more (p.cut+1) e
  · exact h.step i e

lemma aligned_fold (w : List Launch) (p : Race) (h : Aligned p.original p.enlarged p.cut) :
    let q := w.foldl send p
    Aligned q.original q.enlarged q.cut := by
  induction w generalizing p with
  | nil => exact h
  | cons z w ih => exact ih (send p z) (aligned_send p h z)

lemma dominates_of_aligned (p : Race) (g : Aligned p.original p.enlarged p.cut) :
    Dominates p := by
  refine ⟨⟨fun j hj => (g.1 j hj).1,fun j hj => (g.2 j hj).1⟩,
    fun j hj => (g.1 j hj).2,fun j hj => (g.2 j hj).2,?_⟩
  intro u j
  dsimp only
  unfold imageSite
  split
  next hj =>
    have h := g.1 j hj
    rw [h.score_eq]
    exact le_max_of_le_left (add_le_add h.2 le_rfl)
  next hj =>
    have h := g.2 j (by omega)
    rw [h.score_eq,show u * ((↑(j+1) : ℝ)) - u = u*j by push_cast; ring]
    exact le_max_of_le_right (add_le_add h.2 le_rfl)

end Competition

end TetrominoDeposition.Cell
