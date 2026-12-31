/-
Le Chen. First statement only: the noise along every segment of every
path. Book, Chapter 19 (L:mix-redraw), for a general noise meant to cover the fractions 0 ≤ α
≤ 1. The noise is centred.
-/
module

public import TetrominoDeposition.Mix.NoiseModel
public import TetrominoDeposition.Statement
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set
open scoped NNReal

namespace TetrominoDeposition.Mix

open Graphical (Counts Time)

/-- Rate-one clocks and an independent noise with independent sites and increments. The
exponential bound has one constant for all fractions: e/2, from Chapter 19. -/
structure StickyNoise {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (N : Ω → Counts) (W : Ω → Noise) : Prop where
  clocks : RateOne P N
  measurable : Measurable W
  indep : IndepFun N W P
  sites : iIndepFun (fun i ω => W ω i) P
  cadlag : ∀ᵐ ω ∂P, ∀ i, IsCadlag (W ω i)
  increments : ∀ i, HasIndepIncrements (fun t ω => W ω i t) P
  exponential : ∀ i s t, s ≤ t → ∀ θ : ℝ, |θ| ≤ 1 →
    Integrable (fun ω => Real.exp (θ * (W ω i t - W ω i s))) P ∧
    (∫ ω, Real.exp (θ * (W ω i t - W ω i s)) ∂P) ≤
      Real.exp (Real.exp 1 / 2 * θ ^ 2 * ((t : ℝ) - s))

/-- L:mix-redraw. One exceptional set serves all starting ages, just before or after a
ring, and all later cuts. The length of c is the number of choices. With reward 0 the last
entry of a path is its noise alone. The constants are absolute. -/
def RedrawBound.{v} : Prop :=
  ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts) (W : Ω → Noise), StickyNoise P N W →
    ∀ (R : ℝ) (A B : Time) (Y : Finset ℤ), 1 ≤ R → A ≤ B → (B : ℝ) - A ≤ 2 * R →
      P.real {ω | ¬ ∀ x ∈ Y, ∀ t ∈ Icc A B, ∀ a ∈ Icc A t,
        ∀ (e : Bool) (c : List ℤ) (y : ℤ) (q : ℝ), NoiseRoute 0 (N ω) (W ω) a e t x c y q →
          (c.length : ℝ) ≤ 30 * R ∧ |(y : ℝ) - x| ≤ 30 * R ∧ |q| ≤ 20 * R} ≤
        3 * Y.card * Real.exp (-3 * R)

end TetrominoDeposition.Mix
