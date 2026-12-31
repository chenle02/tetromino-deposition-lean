/-
Le Chen. A gain at an integer tie, with a price interval for tilts. Book, Chapters 13 and 14.
For the comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by
Scott Armstrong. -/
module

public import TetrominoDeposition.Cell.LinePrice
public import TetrominoDeposition.Cell.AllTies

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Competition

universe v

theorem tieGain : TieGain.{v} := by
  intro M hm
  obtain ⟨c,C,hc,hC,hb⟩ := gridControl.{v} 22 M (by norm_num) hm
  refine ⟨c,C + ⌈M⌉₊.factorial,hc,by positivity,?_⟩
  intro α Ω _ P _ N B h T hT rate U A
  obtain ⟨m,_,hf,hl⟩ := hb T hT
  obtain ⟨G,hg,he,hs⟩ := tie_set h.1 hT m
  refine ⟨G,hg,?_,?_⟩
  · rw [add_mul]
    exact he.trans (add_le_add (hl _ (source_bound hT) Ω P N h.1) (price_decay M T hT))
  intro y hy hit X
  have hz : 0 ≤ rate :=
    div_nonneg (mul_nonneg hc.le α.property.1) (sq_nonneg _)
  have ht := pays_at_tie h hT hy (hf α) hs
  refine ⟨ht,sum_flat_ties h T hy hz {ω | hit 0 ω ∧ ω ∈ G} ht,?_⟩
  intro u b δ hu hd
  refine pays_on h hT hy hu hd (hf α) hs ?_
  rintro ω ⟨hx,hw,hp,hl⟩
  exact ⟨hx,hw,hp.le,hl,fun he => (hp.ne' he).elim⟩

end TetrominoDeposition.Cell
