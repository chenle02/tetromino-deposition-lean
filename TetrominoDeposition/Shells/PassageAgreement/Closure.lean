/-
Le Chen. Passage agreement, the first conjunct of LineInput. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.PassageAgreement.Triples
public import TetrominoDeposition.Cell.PassageClosure

@[expose] public section
noncomputable section

open Set Function

namespace TetrominoDeposition.Shells

open Graphical

open PassageAgreement

/-- H01a. The ordinary history on the second half reads physical (s,t],
starting at output i. Its largest reward at input y is the passage y,i. -/
theorem passageAgreement : PassageAgreement := by
  intro n hn b u s t hst X a c i
  refine ⟨triples hn.1 b u hst i,?_⟩
  intro y
  change Best (History.reward '' {p | Endpoints (axis n b u) none (pre t) (pre s) i y p})
    (Cell.passage n (Cell.marks b) s t y i)
  rw [endpoint_values hn.1 b u hst]
  by_cases h : Cell.passage n (Cell.marks b) s t y i = ⊥
  · exact .inl ⟨Cell.passage_bot.mp h,h⟩
  · obtain ⟨q,hq,_⟩ := Cell.optimal_weight hn hst h
    exact .inr ⟨q,(Cell.passage_coe hn hst).mp hq,hq⟩

end TetrominoDeposition.Shells
