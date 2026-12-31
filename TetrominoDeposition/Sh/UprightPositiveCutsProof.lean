/-
Le Chen. T:sh-order, I13 R1. L:sh-i13. Retain the two ordinary witnesses and control all
six options at actual cuts. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightPositiveCutsProofRetain
public import TetrominoDeposition.Sh.UprightPositiveCutsProofActual
public import TetrominoDeposition.Sh.UprightPositiveCutsProofLift

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh

open Upright.Refill.First

/-- The diameter exponent precedes the cap and all motion tolerances. The gradient and mass bounds
already supply the witnesses and moment estimates needed here. The public interface retains
every input. -/
theorem uprightPositiveCuts.{u} : UprightPositiveCuts.{u} where
  exponent := exponent
  positive := by
    intro paths prices S g hs hu _ C₅ P₅ _ hP hw hm c hc hd b₀ hb _
      ρ ζ hr hρ hz hz'
    have hρ' := (lt_min_iff.mp hρ).1
    have hz₁ : ζ ≤ 1 := by linarith
    exact ⟨retain paths hs prices hw hm hc hd hP hb hr hρ hz hz',
      fun _ he => actual paths hs ⟨hr,hρ'⟩ (hP.trans hb) hz₁ hu he,
      clock prices hm,lift prices hw hm hP hz₁⟩

end TetrominoDeposition.Sh
