/-
Le Chen. Book, Chapter 4, fixing either end of a path. Path and flow conventions from
Graphical.Target.
-/
module

public import TetrominoDeposition.Cell.JoinRoute
public import TetrominoDeposition.Cell.PassageValue

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {b : Marks} {s r t : Time} {w : Set Time}
  {x y z q a d : ℤ} {cs l e : List ℤ}

lemma join_bound (hn : good n) (hsr : s ≤ r) (hrt : r ≤ t) :
    passage n b s r x z + passage n b r t z y ≤ passage n b s t x y := by
  by_cases he : passage n b s r x z = ⊥
  · simp [he]
  by_cases hl : passage n b r t z y = ⊥
  · simp [hl]
  obtain ⟨a,eq,e,earlier⟩ := optimal_weight hn hsr he
  obtain ⟨d,eq',l,later⟩ := optimal_weight hn hrt hl
  rw [eq,eq',← WithBot.coe_add]
  exact best_weight hn (hsr.trans hrt) ⟨l ++ e,join_route hsr hrt later earlier⟩

lemma cut_max (hn : good n) (hsr : s ≤ r) (hrt : r ≤ t) :
    IsGreatest (range fun z => passage n b s r x z + passage n b r t z y)
      (passage n b s t x y) := by
  refine ⟨?_,?_⟩
  · by_cases h : passage n b s t x y = ⊥
    · exact ⟨y, le_antisymm (join_bound hn hsr hrt) (h.symm ▸ bot_le)⟩
    obtain ⟨q,eq,cs,hcs⟩ := optimal_weight hn (hsr.trans hrt) h
    obtain ⟨z,l,e,a,d,hl,he,_,rfl⟩ := cut_route hsr hrt hcs
    refine ⟨z, le_antisymm (join_bound hn hsr hrt) ?_⟩
    rw [eq, WithBot.coe_add]
    exact add_le_add (best_weight hn hsr ⟨e,he⟩) (best_weight hn hrt ⟨l,hl⟩)
  · rintro _ ⟨z,rfl⟩
    exact join_bound hn hsr hrt

theorem through_cut (hn : good n) (hsr : s ≤ r) (hrt : r ≤ t) :
    ThroughCut n b s r t x y := by
  refine ⟨fun _ _ => ⟨cut_route hsr hrt,?_⟩,cut_max hn hsr hrt⟩
  rintro ⟨z,l,e,a,d,hl,he,rfl,rfl⟩
  exact join_route hsr hrt hl he

end TetrominoDeposition.Cell
