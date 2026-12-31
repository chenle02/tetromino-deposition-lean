/-
Le Chen. T:sh-order, SQ3 unit W3. Real offers for the stationary anchor profile. Book, Chapter
20.
-/
module

public import TetrominoDeposition.Sh.AnchorWalkClosure
public import TetrominoDeposition.Endgame.GaussianWindowClosure

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace TetrominoDeposition.Sh

universe u

/-- **Unit W3.** The comparison `gaussianWindow` with the properties of P that V1 gives. -/
theorem anchorReplacement : AnchorReplacement.{u} := by
  intro hq σ hσ hs δ D h0 h1 mix step b p c p0 c0 hb
  have _ := hσ.1.1
  obtain ⟨d, d₀, ε, e, K, a1, a2, a3, a4, a5, h, -⟩ :=
    Endgame.gaussianWindow.{u} b p c p0 c0 hb σ δ D h0 h1 (hσ.input hq).1 mix step hs
  exact ⟨d, d₀, ε, e, K, a1, a2, a3, a4, a5, h⟩

end TetrominoDeposition.Sh
