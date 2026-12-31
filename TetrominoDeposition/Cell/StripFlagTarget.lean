/-
Le Chen. A measurable parent flag unchanged by every child replacement. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripIntegralTarget

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Cell

open Chord Graphical

/-- Use the parent average from ClipTranslations. One binary version
works for all children, moving coordinates and fresh films. -/
def StripFlag : Prop :=
  ∀ (α : unitInterval) (ρ : Measure Film) [IsProbabilityMeasure ρ],
    MarkedClocks α ρ frames flags →
    ∀ (t s : Time) (F : Catalogue → ℝ) (side : Bool) (m z q : ℝ),
      AEMeasurable (F ∘ tape) ρ →
      let I := parentTest ρ tape F side m z q t s ∘ tape
      ∃ w : Film → ℝ, Measurable w ∧ (∀ f, w f = 0 ∨ w f = 1) ∧
        w =ᵐ[ρ] I ∧
        (∀ A : Set Film, ρ.real {f | w f = 1 ∧ f ∉ A} =
          ρ.real {f | I f = 1 ∧ f ∉ A}) ∧
        ∀ h l : Time, h+l ≤ s → ∀ (v : SlideList) (f g : Film),
          w (refreshChild (t+h) l v f g) = w f

end TetrominoDeposition.Cell
