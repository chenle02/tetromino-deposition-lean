/- Le Chen. Statement only: L:mix-n-f08 for one field, repaired. It replaces
`UniformReturn` of Mix/ReturnTarget, which is false: that statement asks for its paths for almost
every p of `fieldLaw X`, a law on all functions of the age, whose null sets see countably many ages
only. Here the paths are asked for almost every point of every diagram with the same fraction. The
rest of the statement is unchanged. Book, Chapter 19.

The spaces and measures. There is one "almost every", in `EveryField`: almost every ω of the sample
space T of a diagram Y, for the probability `Y.law` on T, where T, its σ-algebra and Y are any with
`Y.α = X.α`. It is never for a measure on `Counts × Noise` or on the inputs of a box. The two
chances are taken with `fieldLaw X`, the image of `X.law` on `Counts × Noise`, and only of
measurable sets of box inputs: there it equals the chance for `X.law` that the box input of ω is in
the set.
-/
module

public import TetrominoDeposition.Mix.ReturnTarget

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix

open Graphical (Counts Time)
open Ages (Diagram)

/-- P holds for the sticky clocks and the noise of almost every point, in every diagram with the
fraction of X. The sample spaces carry paths, so P may speak of all ages. The field with a redrawn
box is the field of such a diagram (`swapLaw`). -/
def EveryField.{v} {S : Type v} [MeasurableSpace S] (X : Diagram S)
    (P : Counts × Noise → Prop) : Prop :=
  ∀ (T : Type v) [MeasurableSpace T] (Y : Diagram T), Y.α = X.α →
    ∀ᵐ ω ∂Y.law, P (eClocks Y ω, sNoise Y ω)

/-- L:mix-n-f08 for one field. At a gain b where twice the gain costs at most eight times as much
there are a width w and a unit of length l₀, both at most C b^(-6). At every multiple l of l₀ with
l ≥ C b^(-6), every slab and every centre there are two tests. The first reads the sites within w,
has chance at least exp(-1.1 l I(b)) and gives the path that returns with the gain b l. The second
reads the sites within B l and has chance at most 3 exp(-1.75 l I(b)), once for each exclusion and
once for a path that leaves the region. When it does not occur, both exclusions of `GoodChange`
hold, at 3 b l for one piece and at 0.995 b l for two pieces without a common point.
The same two tests serve every diagram with the fraction of X. -/
def UniformReturnEvery.{v} : Prop :=
  ∃ C B : ℝ, 1 ≤ C ∧ 1 ≤ B ∧ ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (b : ℝ),
    0 < b → b ≤ 1/2 → stickyRate X (2*b) ≤ 8 * stickyRate X b →
      ∃ w l₀ : ℕ, 1 ≤ w ∧ 1 ≤ l₀ ∧ (w:ℝ) ≤ C * b^(-6:ℝ) ∧ (l₀:ℝ) ≤ C * b^(-6:ℝ) ∧
        ∀ m : ℕ, C * b^(-6:ℝ) ≤ ((m * l₀ : ℕ) : ℝ) → ∀ (s : Time) (x₀ : ℤ),
          let l : Time := ((m * l₀ : ℕ) : Time)
          let g : ℝ := X.speed 0
          ∃ (F₁ : Set (closeSites x₀ w → Time → ℕ × ℝ))
            (F₂ : Set (closeSites x₀ (B * l) → Time → ℕ × ℝ)), MeasurableSet F₁ ∧ MeasurableSet F₂ ∧
            Real.exp (-(1.1 * l * stickyRate X b)) ≤
              (fieldLaw X).real {p | fieldBox x₀ w s l p ∈ F₁} ∧
            (fieldLaw X).real {p | fieldBox x₀ (B * l) s l p ∈ F₂} ≤
              3 * Real.exp (-(1.75 * l * stickyRate X b)) ∧
            EveryField X fun p =>
              (fieldBox x₀ w s l p ∈ F₁ → ∃ (c : List ℤ) (q : ℝ),
                NoiseRoute X.d p.1 p.2 s true (s + l) x₀ c x₀ q ∧ g * l + b * l ≤ q) ∧
              (fieldBox x₀ (B * l) s l p ∉ F₂ →
                (∀ s' e t x c y q, ¬ HighPiece X.d p.1 p.2 s (s + l) x₀ w g (3 * (b * l))
                  s' e t x c y q) ∧
                ∀ s₁ e₁ t₁ x₁ c₁ y₁ q₁ s₂ e₂ t₂ x₂ c₂ y₂ q₂,
                  HighPiece X.d p.1 p.2 s (s + l) x₀ w g (0.995 * (b * l)) s₁ e₁ t₁ x₁ c₁ y₁ q₁ →
                  HighPiece X.d p.1 p.2 s (s + l) x₀ w g (0.995 * (b * l)) s₂ e₂ t₂ x₂ c₂ y₂ q₂ →
                    ∃ v z, Visits X.d p.1 p.2 s₁ e₁ t₁ x₁ c₁ y₁ q₁ v z ∧
                      Visits X.d p.1 p.2 s₂ e₂ t₂ x₂ c₂ y₂ q₂ v z)

/-- The supply of good changes from the rate and the repaired estimates for one field. -/
def GoodChangeSupplyEvery.{v} : Prop :=
  UniformStickyRate.{v} → UniformReturnEvery.{v} → UniformGoodChange.{v}

end TetrominoDeposition.Mix
