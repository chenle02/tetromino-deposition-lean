/- Le Chen. P:sh-chord, B3. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.ChordEdge.Near.Mean
public import TetrominoDeposition.Sh.ChordEdge.Near.Finish

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh.ChordEdge

/-- The rule maximizes the score at tilt M/r, with ties broken by the
least displacement. The same rule works for all approximation tolerances. -/
theorem nearWinner.{w} (h₁ : Boxes.{w}) (h₂ : ChoicesAndJoin.{w}) : NearWinner.{w} := by
  intro μ _ hμ Ω _ P _ N B hc
  dsimp only
  intro hg hp
  obtain ⟨_,_,_,_,_,_,hh⟩ := h₁ μ hμ
  obtain ⟨hs,_,_,_,hx⟩ := hh Ω P N B hc
  obtain ⟨a,ha,ha₁,_,hj⟩ := h₂.2 μ hμ Ω P N B hc hg hp
  exact ⟨fun r T => Near.tilted (chordTime μ r)
      (scale μ P N B (chordSpeed μ P N B 0) T r / r),
    Near.finish hμ hc hs (Near.mean hμ hc hs (hx hg).2 ha ha₁ hj)⟩

end TetrominoDeposition.Sh.ChordEdge
