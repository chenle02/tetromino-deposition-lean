/-
Le Chen. First shared maximizing site in two backward searches. Book, Chapters 13, 14 and 15.
The comparison follows an idea that Chapter 13 credits to the Hexagon preprint contributed by Scott
Armstrong. -/
module

public import TetrominoDeposition.Cell.VacancyOffer

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Competition

theorem firstShared : FirstShared := by
  intro y hy a w i e h x δ p H hd hd' hl hr hp hg
  obtain ⟨j,hj⟩ := hg
  obtain ⟨rfl,hm⟩ := common_neighbour hl hr hp hj
  obtain ⟨s,hs,ho⟩ := two_origins hm hl hr hp hj
  have ha : Aligned p.original p.enlarged p.cut :=
    aligned_fold w (beginRace y a) (aligned_start y hy a)
  obtain ⟨hi,hk⟩ := origins.boundary hm ho (grid_prefix y a w) ha hd hd'
  have hj' : 2*p.cut+1-i = j := by omega
  change contact p i true h x δ
  unfold contact
  dsimp only
  rw [hj']
  refine ⟨rfl,hi.imp And.left And.left,hj,s,hs,(hk.scores ha).1,(hk.scores ha).2,?_,?_⟩
  · intro he
    subst δ
    exact contact_tie ha hk hi
  · intro he
    exact contact_strict ha hk he hi

end TetrominoDeposition.Cell
