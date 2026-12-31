/-
Le Chen. T:sh-order, I14b and I14c. W2 and W3 of the bar, and the
input of J2.
-/
module

public import TetrominoDeposition.Sh.UprightMatch.Reconstruction
public import TetrominoDeposition.Sh.UprightMatch.Equality
public import TetrominoDeposition.Sh.UprightMatch.Input.Closure

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh

universe u

open Upright.Matching

theorem uprightMatched : UprightMatched.{u} where
  arrays paths _ _ _ hS _ _ := Upright.MatchPort.equality paths hS
  input paths U S g hS _ eight lines eq est P₅ _ hmass b₀ _ ρ ζ a hρ hζ ha _ meet M hM := by
    obtain ⟨B,F,rfl,rfl,rfl,rfl,rfl,geo,shell,hc⟩ :=
      Build.select (a := a) hS hM est lines eq hρ meet
    exact ⟨B,rfl,rfl,rfl,rfl,rfl,geo,shell,
      Build.geometry paths U hS eight hmass ⟨hρ,hζ,ha⟩ hM geo hc⟩

end TetrominoDeposition.Sh
