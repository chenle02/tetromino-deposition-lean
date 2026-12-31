/-
Le Chen. Truncating the weighted strip covariance on the original film. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripClipTarget
public import TetrominoDeposition.Cell.RetainedStripsTarget

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Cell

open Chord Graphical

/-- Keep strips −K through K in the moving coordinates. On the right,
replace all other rows of the fresh child by a second independent film.
The last factor is the energy before averaging translations. -/
def StripTruncation : Prop :=
  ∀ (α : unitInterval) (ρ : Measure Film) [IsProbabilityMeasure ρ],
    MarkedClocks α ρ frames flags →
    ∀ (a l : Time) (v : SlideList), endsBy v l →
      let μ := ρ.map tape
      let X := refreshChild a l v
      let Y := fun f => tape (windFilm v (late a f))
      let R := fun f => (frames f, flags f)
      ∀ (W L K : ℕ) (B : ℝ), 0 < W → 0 ≤ B →
        ∀ (w : Film → ℝ) (G Z : Counts × Bits → ℝ),
          Measurable w → (∀ᵐ f ∂ρ, 0 ≤ w f ∧ w f ≤ 1) →
          (∀ᵐ f ∂ρ, ∀ᵐ g ∂ρ, w (X f g) = w f) →
          Measurable G → MemLp (G ∘ R) 2 ρ → Measurable Z →
          (∀ᵐ f ∂ρ, |Z (R f)| ≤ 2*B) →
          let V := fun f => stripAverage W L (Z ∘ readChild a l v f)
          (∀ᵐ f ∂ρ, (∫ x, V f x ∂μ) = 0) →
          let D := fun (i : ℤ) f => stripDiff μ W (V f) i (Y f)
          let U := fun f => V f (Y f)
          let S := retainedRows W K
          let Q := ρ.prod (ρ.prod ρ)
          let Δ := fun p : Film × Film × Film =>
            G (R (X p.1 p.2.1)) - G (R (X p.1 (spliceRows S p.2)))
          let e := pairing ρ (G ∘ R) (w * U) -
            ∑ i ∈ shifts K, pairing ρ (G ∘ R) (w * D i)
          MemLp Δ 2 Q ∧ MemLp U 2 ρ ∧
          (∫ f, U f ^ 2 ∂ρ) ≤ (∫ f, Z (R f) ^ 2 ∂ρ) ∧
          |e|^2 ≤ (∫ p, Δ p ^ 2 ∂Q) * (∫ f, U f ^ 2 ∂ρ)

end TetrominoDeposition.Cell
