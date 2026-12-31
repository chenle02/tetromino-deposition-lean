/-
Le Chen. Common maximizing initial sites and the first change. Book, Chapters 13, 14 and 15.
For the comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by
Scott Armstrong. -/
module

public import TetrominoDeposition.Cell.SortRows

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {Y : Pair} {Z : Board} {h f : Profile ℝ} {y i j k : ℤ} {u a : ℝ}
  {P A B Q C D : List Letter} {z w : Letter} {p : ℤ → Bool}

lemma sorted_change (hy : 1 ≤ y) (hp : p z.1 = true) (hs : separatedRows p (A ++ z::B))
    (P Q : List Letter) (u : ℝ) :
    turns y u (P ++ A) z (B ++ Q) ↔
      turns y u (P ++ rows p A) z (rows p B ++ rows (opposite p) (A ++ B) ++ Q) := by
  have ha : separatedRows p A := hs.sub fun _ h => List.mem_append_left _ h
  have g : ∀ w ∈ rows (opposite p) A, distant z w := by
    intro w hw
    exact hs z (by simp) w (List.mem_append_left _ (opposite_mem hw).1)
      (by rw [hp,(opposite_mem hw).2]; decide)
  have hl := ((RowEffect.refl P).append ha.sort).turn (.refl (B ++ Q)) z y u
  rw [← List.append_assoc,move_across hy g,← List.append_assoc (rows (opposite p) A)] at hl
  exact hl.trans ((RowEffect.refl _).turn ((sort_suffix hs).append (.refl Q)) z y u)

end Competition

open Competition

theorem interleavedTurn : InterleavedTurn := by
  intro y hy u p P A z B Q hp hs D
  refine ⟨fun h => ?_,sorted_change hy hp hs P Q u⟩
  have ht := hs.sort.read h
  simpa [D,Competition.rows,Competition.opposite,hp,List.append_assoc] using ht

end TetrominoDeposition.Cell
