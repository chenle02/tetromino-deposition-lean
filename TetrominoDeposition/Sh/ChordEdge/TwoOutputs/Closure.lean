/- Le Chen. P:sh-chord, B4. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.ChordEdge.TwoOutputs.AgeSpread
public import TetrominoDeposition.Sh.ChordEdge.TwoOutputs.Small
public import TetrominoDeposition.Sh.ChordEdge.Near.Closure

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh.ChordEdge

/-- The real-age separation estimate holds with one constant for all
pairs. The small-square estimate is about the limiting speed. -/
theorem twoOutputs.{w} (h₁ : Boxes.{w}) (h₂ : ChoicesAndJoin.{w}) (h₃ : NearWinner.{w}) :
    TwoOutputs.{w} := by
  intro μ _ hμ Ω _ P _ N B hc
  dsimp only
  intro hg hp
  obtain ⟨_,_,_,_,_,_,hh⟩ := h₁ μ hμ
  obtain ⟨hs,_⟩ := hh Ω P N B hc
  obtain ⟨d,hd,hd₁,_,hj⟩ := h₂.2 μ hμ Ω P N B hc hg hp
  obtain ⟨χ,hw⟩ := h₃ μ hμ Ω P N B hc hg hp
  have hsp := TwoOutputs.ageSpread hμ hc hs hd hd₁ hj
  exact ⟨hsp,TwoOutputs.small hμ hc hs hsp hw⟩

/-- The actual B3 proof discharges the third premise on the same law. -/
theorem twoOutputsFromBoxes.{w} (h₁ : Boxes.{w}) (h₂ : ChoicesAndJoin.{w}) :
    TwoOutputs.{w} := twoOutputs h₁ h₂ (nearWinner h₁ h₂)

end TetrominoDeposition.Sh.ChordEdge
