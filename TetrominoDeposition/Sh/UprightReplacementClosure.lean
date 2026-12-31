/-
Le Chen. T:sh-order, I16c proved: maxima of the bar's profile with arbitrary real offers.
Book, Chapter 20. The bar's copy of `AnchorReplacementClosure`.
-/
module

public import TetrominoDeposition.Sh.UprightSquaresTarget
public import TetrominoDeposition.Sh.UprightWalkClosure
public import TetrominoDeposition.Endgame.GaussianWindowClosure

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace TetrominoDeposition.Sh

universe u

/-- **I16c.** The comparison `gaussianWindow` with the properties of the profile from I8. -/
theorem uprightReplacement : UprightReplacement.{u} := by
  intro hq σ hσ hs δ D h0 h1 mix step b p c p0 c0 hb
  have _ := hσ.1.1
  obtain ⟨d, d₀, ε, e, K, a1, a2, a3, a4, a5, h, -⟩ :=
    Endgame.gaussianWindow.{u} b p c p0 c0 hb σ δ D h0 h1 (Upright.Age.profile_input hq hσ).1
      mix step hs
  exact ⟨d, d₀, ε, e, K, a1, a2, a3, a4, a5, h⟩

end TetrominoDeposition.Sh
