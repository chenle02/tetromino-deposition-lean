/-
Le Chen. P:sh-chord B2. Two measurable choices and joining about a moving centre. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.Joining.JoinAt

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge

open Graphical Cell

/-- P:sh-chord U2, B2. The second support supplies a slower box.
The skew product construction uses both drift rules with the same d. -/
theorem choicesAndJoin.{w} : ChoicesAndJoin.{w} := by
  refine ⟨Joining.exchange,?_⟩
  intro μ hμp hμ Ω _ P _ N B h
  dsimp only
  intro h₁ h₂
  obtain ⟨D,c,C,_,_,hC,hb⟩ := boxes.{w} μ hμ
  obtain ⟨hf,_,hl,ht,hs⟩ := hb Ω P N B h
  obtain ⟨p,hp,hp'⟩ := h₂
  obtain ⟨d,hd,hd',hchoices⟩ := Joining.two hμ h hC hf hl ht (hs h₁).2 hp' hp
  exact ⟨d,hd,hd',hchoices,Joining.join_at hμ h hd hd' hchoices⟩

end TetrominoDeposition.Sh.ChordEdge
