/-
Le Chen. L:goe-stationary, E:goe-stationary-1, statement only: the stationary profile of the
flat line, rescaled, converges in law to two-sided Brownian motion of rate D. Then the
estimates on the profile that its proof uses, for the same law and the same D. Book, Chapter
18 (the statement, the proof, D). The second part of the lemma, E:goe-stationary-2, is not
stated here.
-/
module

public import TetrominoDeposition.Goe.ConstantsTarget
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import Mathlib.Probability.Moments.Variance

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Goe

open Graphical

/-! ### The rescaled profile -/

/-- The function on the line that is Y at the integers and linear between them. -/
def interpolated (Y : Profile ℝ) (u : ℝ) : ℝ :=
  (1 - Int.fract u) * Y ⌊u⌋ + Int.fract u * Y (⌊u⌋ + 1)

/-- P_n^sc: the value n^(-1/3) Y i at the site i n^(-2/3), and linear between the sites. -/
def scaledPath (n : ℝ) (Y : Profile ℝ) (x : ℝ) : ℝ :=
  interpolated Y (n ^ (2 / 3 : ℝ) * x) / n ^ (1 / 3 : ℝ)

/-! ### The limit -/

/-- β is the law of two-sided Brownian motion of variance rate V, pinned at zero, on the
continuous functions on the line. -/
structure BrownianLaw (V : ℝ≥0) (β : Measure C(ℝ, ℝ)) : Prop where
  pinned : ∀ᵐ f ∂β, f 0 = 0
  independent : HasIndepIncrements (fun (x : ℝ) (f : C(ℝ, ℝ)) => f x) β
  gaussian : ∀ x y : ℝ, x ≤ y →
    HasLaw (fun f : C(ℝ, ℝ) => f y - f x) (gaussianReal 0 (V * (y - x).toNNReal)) β

/-- The rescaled profile of law σ converges in law to β as n → ∞ through the reals, for
uniform convergence on compact sets. The first clause determines X. -/
def ScaledLimit (σ : Gaussian.Law) [IsProbabilityMeasure σ] (β : Measure C(ℝ, ℝ))
    [IsProbabilityMeasure β] : Prop :=
  ∃ X : ℝ → Profile ℝ → C(ℝ, ℝ), (∀ n Y x, X n Y x = scaledPath n Y x) ∧
    TendstoInDistribution X atTop id (fun _ => σ) β

/-- **L:goe-stationary, E:goe-stationary-1.** At every positive fraction, for the law σ of the
profile of the flat start and its variance per step D: the rescaled profile converges to
Brownian motion of rate D, and Var P(j) / j tends to D. Clock spaces are in `Type`. -/
def ProfileScaling : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → ∀ (σ : Gaussian.Law) [IsProbabilityMeasure σ] (D : ℝ≥0),
    FlatProfile.{0} α σ → StepVarianceOf σ D →
      (∃ (β : Measure C(ℝ, ℝ)) (_ : IsProbabilityMeasure β), BrownianLaw D β ∧
        ScaledLimit σ β) ∧
      Tendsto (fun j : ℕ => variance (fun Y : Profile ℝ => Y j) σ / (j : ℝ)) atTop (𝓝 (D : ℝ))

/-! ### The estimates on the profile -/

/-- **The export.** For the same σ and D, the four hypotheses of
`Gaussian.ConditionalReplacement` at one exponent δ. The proof of `lineConstants` obtains them
and does not keep `Gaussian.Squares`. -/
def SquaresExport : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → ∀ (σ : Gaussian.Law) [IsProbabilityMeasure σ] (D : ℝ≥0),
    FlatProfile.{0} α σ → StepVarianceOf σ D →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ Gaussian.ProfileInput σ ∧ Gaussian.Mixed σ δ ∧
        Gaussian.StepVariance σ δ D ∧ Gaussian.Squares σ δ D

end TetrominoDeposition.Goe
