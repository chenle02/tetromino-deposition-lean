/-
Le Chen. Reading the translated strip differences on the original film. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripIntegralTarget
public import TetrominoDeposition.Cell.StripSquaresTarget

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Cell

open Chord Graphical

/-- Read a bounded child variable on the refreshed record, then average
its translations. The strip difference on the wound restart of the
original film represents the revealed difference in every fresh section. -/
def StripReadback : Prop :=
  ∀ (a l : Time) (v : SlideList), endsBy v l →
    ∀ (α : unitInterval) (ρ : Measure Film) [IsProbabilityMeasure ρ],
      MarkedClocks α ρ frames flags →
      let μ := ρ.map tape
      let X := refreshChild a l v
      let Y := fun f => tape (windFilm v (late a f))
      ∀ (W L : ℕ) (B : ℝ) (Z : Counts × Bits → ℝ),
        0 < W → 0 ≤ B → Measurable Z →
        (∀ᵐ f ∂ρ, |Z (frames f, flags f)| ≤ 2*B) →
        let U := fun f => Z ∘ readChild a l v f
        let V := fun f => stripAverage W L (U f)
        let D := fun (i : ℤ) f => stripDiff μ W (V f) i (Y f)
        Measurable (Function.uncurry V) ∧
        (∀ᵐ f ∂ρ, (∀ᵐ x ∂μ, |U f x| ≤ 2*B) ∧ (∀ᵐ x ∂μ, |V f x| ≤ 2*B)) ∧
        ∀ i : ℤ, Measurable (D i) ∧
          (∀ f g, D i (X f g) = stripDiff μ W (V f) i (tape g)) ∧
          ∀ᵐ f ∂ρ, ∃ A : Catalogue → ℝ, Measurable A ∧
            (∀ᵐ x ∂μ, |A x| ≤ 2*B) ∧
            ∀ᵐ g ∂ρ, D i (X f g) = stripDiff μ W A i (tape g)

end TetrominoDeposition.Cell
