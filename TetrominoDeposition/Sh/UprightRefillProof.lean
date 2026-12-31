/-
Le Chen. T:sh-order, I13. L:sh-i13, R2–R4. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofRegular
public import TetrominoDeposition.Sh.UprightRefillProofReplacement
public import TetrominoDeposition.Sh.UprightRefillProofMonitor

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh

open Upright.Refill
universe u

theorem uprightRefill : UprightRefill.{u} where
  regular := fun _ _ _ hs _ hu _ _ b hρ _ hz _ =>
    regular_radii hs hu hρ hz b
  replace := fun _ _ _ hs _ _ _ b hρ _ _ _ =>
    Box.replacement hs hρ b
  meetings := fun _ _ _ hs _ hE hI _ _ _ hρ _ _ _ hp hR hP =>
    meetings hs hρ hE hI hp hR hP

end TetrominoDeposition.Sh
