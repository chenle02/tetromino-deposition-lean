/-
Le Chen. Exterior agreement for a refreshed child in moving coordinates. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripFilmTarget
public import TetrominoDeposition.Cell.StripRefreshTarget
public import TetrominoDeposition.Cell.SlideEvents
public import TetrominoDeposition.Cell.UndoWinds

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Cell

open Chord Graphical

/-- One plan for the child works for every strip width and index.
The exterior test is on physical films, including the replacement. -/
def StripAgreement : Prop :=
  ∀ (T a l : Time) (ν : ℝ), a+l ≤ T →
    let c := -ν * ((T : ℝ) - a)
    ∃ (v : SlideList) (K : Finset Time), endsBy v l ∧
      (∀ r ∈ Ioc 0 l, r ∉ K → kickAt v r = ⌊c+ν*r⌋) ∧
      ∀ (α : unitInterval) (ρ : Measure Film) [IsProbabilityMeasure ρ],
        MarkedClocks α ρ frames flags →
        ∀ W : ℕ, 0 < W → ∀ i : ℤ,
          let S := (inStrip W i)ᶜ
          let F := stripTimes T a (a+l) ν W i
          ∀ᵐ f ∂ρ, ∀ᵐ p ∂ρ.prod ρ,
            let R := readChild a l v f
            sameExterior T F (R (tape p.1)) (R (takeRows S (tape p.1) (tape p.2)))

end TetrominoDeposition.Cell
