/-
Le Chen. A centred section for the clipped and translated child. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripReadbackTarget

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Cell

open Chord Graphical

/-- Choose one measurable version of the clipped child before choosing
the moving coordinates or the translations. Its section is centred under
fresh replacement and its translated value recovers the original average. -/
def StripClip : Prop :=
  ∀ (α : unitInterval) (ρ : Measure Film) [IsProbabilityMeasure ρ],
    MarkedClocks α ρ frames flags →
    ∀ (t s h l : Time), h+l ≤ s →
      ∀ (B : ℝ) (Φ : Catalogue → ℝ), 0 ≤ B → MemLp (Φ ∘ tape) 2 ρ →
        let C := clippedChild ρ tape Φ t s h l B
        let a := t+h
        let μ := ρ.map tape
        ∃ Z : Counts × Bits → ℝ, Measurable Z ∧
          (∀ᵐ f ∂ρ, Z (frames f, flags f) = C (tape f) ∧
            |Z (frames f, flags f)| ≤ 2*B) ∧
          ∀ (v : SlideList) (W L : ℕ), endsBy v l → 0 < W →
            let X := refreshChild a l v
            let Y := fun f => tape (windFilm v (late a f))
            let U := fun f => Z ∘ readChild a l v f
            let V := fun f => stripAverage W L (U f)
            (∀ᵐ f ∂ρ, (∫ x, U f x ∂μ) = 0 ∧ (∫ x, V f x ∂μ) = 0) ∧
            (∀ᵐ f ∂ρ, V f (Y f) = averageSlide C a l W L (tape f)) ∧
            ∀ f g, V (X f g) (Y (X f g)) = V f (tape g)

end TetrominoDeposition.Cell
