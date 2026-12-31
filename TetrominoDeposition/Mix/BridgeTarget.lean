/-
Le Chen. Statement only: the marked line of `Ages.Diagram`, in sticky
units, is the layer with rate-one clocks, centred S noise and reward √α. Book, L:sticky-paths
in Chapters 4 and 14.
-/
module

public import TetrominoDeposition.Mix.CentredNoise
public import TetrominoDeposition.Mix.NoiseTarget
public import TetrominoDeposition.Ages.StickyClock
public import TetrominoDeposition.Cell.StreamsTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Mix

open Graphical (Counts Time Profile)
open Ages (Diagram)

variable {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω)

/-- The E marks on the sticky clock. -/
def eClocks (ω : Ω) : Counts := fun i s => Cell.stream true (X.N ω) (X.B ω) i (X.physical s)

/-- The S marks on the sticky clock, centred and scaled: √α (M - s (1-α)/α). -/
def sNoise (ω : Ω) : Noise := fun i s =>
  X.d * Cell.stream false (X.N ω) (X.B ω) i (X.physical s) - X.drift * s

/-- The bridge. The clocks and the noise have the laws of the sticky layer. On one full
event, for all profiles, ages, sites and slopes: the evolution is the trajectory of that
layer; the score of an interval is the largest value over its paths; and the score between
two sites is the largest value over the paths that join them. -/
def StickyBridge.{w} : Prop :=
  ∀ (Ω : Type w) [MeasurableSpace Ω] (X : Diagram Ω),
    CentredNoise (1 - X.α) X.law (eClocks X) (sNoise X) ∧
    ∀ᵐ ω ∂X.law,
      (∀ f : Profile ℝ,
        NoisePath X.d (eClocks X ω) (sNoise X ω) f (fun y s => X.evolve s f ω y)) ∧
      ∀ (a p : Time) (y : ℤ) (u : ℝ),
        let R := noiseRoutes X.d (eClocks X ω) (sNoise X ω) a (a + p) y
        IsGreatest ((fun c => c.2.2 + u * ((c.2.1 : ℝ) - y)) '' R) (X.score a p u y ω) ∧
        ∀ (x : ℤ) (q : ℝ), X.HasScore a p u x y ω q ↔
          IsGreatest ((fun c => c.2.2 + u * ((x : ℝ) - y)) '' {c ∈ R | c.2.1 = x}) q

end TetrominoDeposition.Mix
