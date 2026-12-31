/- Le Chen. T:sh-order (U2). -/
module

public import TetrominoDeposition.Sh.Words

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh

open Graphical Cell

variable {n : Counts} {b : Bits} {s r t : Time} {w : Set Time}
  {x y z q : ℤ} {cs : List ℤ} {ρ u v : ℝ}

lemma split_moves (hsr : s ≤ r) (hrt : r ≤ t) :
    moves ρ n b s y (Ioc s t) cs x v ↔
    ∃ z later earlier a d, moves ρ n b r y (Ioc r t) later z d ∧
      moves ρ n b s z (Ioc s r) earlier x a ∧ cs = later ++ earlier ∧ v = a + d := by
  constructor
  · rintro ⟨⟨q,h⟩,rfl⟩
    obtain ⟨z,l,e,a,d,hl,he,rfl,_⟩ := cut_route hsr hrt h
    exact ⟨z,l,e,_,_,⟨⟨d,hl⟩,rfl⟩,⟨⟨a,he⟩,rfl⟩,rfl,(reward_append ρ l e).trans (add_comm ..)⟩
  · rintro ⟨z,l,e,_,_,⟨⟨d,hl⟩,rfl⟩,⟨⟨a,he⟩,rfl⟩,rfl,rfl⟩
    exact ⟨⟨_,join_route hsr hrt hl he⟩, by rw [reward_append,add_comm]⟩

lemma join_le (hn : good n) (hsr : s ≤ r) (hrt : r ≤ t) :
    best ρ n b s r x z + best ρ n b r t z y ≤ best ρ n b s t x y := by
  by_cases he : best ρ n b s r x z = ⊥
  · simp [he]
  by_cases hl : best ρ n b r t z y = ⊥
  · simp [hl]
  obtain ⟨a,eq,e,earlier⟩ := optimal hn hsr he
  obtain ⟨d,eq',l,later⟩ := optimal hn hrt hl
  rw [eq,eq',← WithBot.coe_add]
  exact le_best hn (hsr.trans hrt)
    ⟨l ++ e,(split_moves hsr hrt).2 ⟨z,l,e,a,d,later,earlier,rfl,rfl⟩⟩

theorem cutLaw : CutLaw := by
  intro ρ _ n hn b s r t hsr hrt x y
  refine ⟨fun _ _ => split_moves hsr hrt,?_,?_⟩
  · by_cases h : best ρ n b s t x y = ⊥
    · exact ⟨y, le_antisymm (join_le hn hsr hrt) (h.symm ▸ bot_le)⟩
    obtain ⟨v,eq,cs,hcs⟩ := optimal hn (hsr.trans hrt) h
    obtain ⟨z,l,e,a,d,hl,he,_,rfl⟩ := (split_moves hsr hrt).1 hcs
    refine ⟨z, le_antisymm (join_le hn hsr hrt) ?_⟩
    rw [eq, WithBot.coe_add]
    exact add_le_add (le_best hn hsr ⟨e,he⟩) (le_best hn hrt ⟨l,hl⟩)
  · rintro _ ⟨z,rfl⟩
    exact join_le hn hsr hrt

end TetrominoDeposition.Sh
