/-
Le Chen. T:sh-order, I10d. Tilted maxima and prescribed bins, P:sh-bar-count III.2. Book,
Chapters 16 and 20. Statement only.
-/
module

public import TetrominoDeposition.Sh.UprightSlabCostsTarget
public import TetrominoDeposition.Shells.TiltedTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Sh.Upright

open Graphical Shells Shells.Variables

universe u

/-- M_t(h) in the bar units. The flat drift is removed once. -/
def excess {Ω : Type*} (N : Ω → Counts) (g : ℝ → ℝ) (h : ℝ) (t : Time) (ω : Ω) : ℝ :=
  field N t h 0 ω - (t : ℝ) * g 0

/-- E:tt-variance. The exponent and prefactor are uniform in m.
The onset in r may depend on the positive integer m. -/
def VarianceBound (S : Scales) (g : ℝ → ℝ) : Prop :=
  ∀ P₀ : ℝ, ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ m : ℕ, 1 ≤ m →
    ∃ r₁ : ℝ, S.t₀ ≤ r₁ ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N →
        ∀ (r : Time) (p : ℝ), r₁ ≤ (r : ℝ) → |p| ≤ P₀ →
          let X := excess N g (p / S.B r) (m*r)
          MemLp X 2 P ∧ variance X P ≤ C * (m : ℝ)^(2-δ) * (S.B r)^2

/-- E:tt-speed. Choose m before r, with a single r threshold for
the full compact set of scaled tilts at this m. -/
def MeanLimit (S : Scales) (g : ℝ → ℝ) : Prop :=
  ∀ P₀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
    ∃ r₁ : ℝ, S.t₀ ≤ r₁ ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N →
        ∀ (r : Time) (p : ℝ), r₁ ≤ (r : ℝ) → |p| ≤ P₀ →
          |(∫ ω, excess N g (p / S.B r) (m*r) ω ∂P) / (m * S.B r) -
            Tilted.gainAt S g r p| ≤ ε

end TetrominoDeposition.Sh.Upright

namespace TetrominoDeposition.Sh

open Shells.Variables

/-- P:tt-tilted, L:tt-uniform-tilt and L:tt-bins for upright bars.
The last two conclusions use real M with independent thresholds
for M and r. They supply the corresponding two inputs of III.3. -/
def UprightTilted.{u} : Prop :=
  UprightPaths.{u} → ∀ (S : Scales) (g : ℝ → ℝ), S.Physical g →
    Upright.Speed.{u} g → Upright.FlatMoments.{u} → Upright.FixedTails.{u} (g 0) S.B →
    Upright.OneScale.{u} (g 0) S → Upright.TwoBins.{u} (g 0) S →
    Upright.VarianceBound.{u} S g ∧ Upright.MeanLimit.{u} S g ∧
      Upright.UniformTilt.{u} S g ∧ Upright.PrescribedBins.{u} S g

end TetrominoDeposition.Sh
