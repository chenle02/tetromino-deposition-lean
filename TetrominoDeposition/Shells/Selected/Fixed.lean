/-
Le Chen. The physical score, comparison and one-time oscillation. Book, Chapters 15 and
16.
-/
module

public import TetrominoDeposition.Shells.Diameter.Target
public import TetrominoDeposition.Cell.BlockTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Variables (Scales)
open Diameter (slab)

open Graphical (Counts)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The existing physical output score with flat initial rewards. -/
def flat (N : Ω → Counts) (B : Ω → Cell.Bits) (t : ℝ) :=
  Cell.scoreFromZero N (Cell.marks ∘ B) .output 0 0 t.toNNReal

/-- The centred first absolute moment and the fixed-score tails in
exponential moment form. No lower bound on the mean deficit is used. -/
def Fixed (P : Measure Ω) (S : Scales) (v : ℝ) (X : ℝ → Ω → ℝ) : Prop :=
  ∃ c C τ : ℝ, 0 < c ∧ 1 ≤ C ∧ 0 < τ ∧ ∀ᶠ t : ℝ in atTop,
    Integrable (X t) P ∧
    c*S.B t ≤ (∫ ω, |X t ω - (∫ w, X t w ∂P)| ∂P) ∧
    Integrable (fun ω => Real.exp (τ * |X t ω - v*t| / S.B t)) P ∧
    (∫ ω, Real.exp (τ * |X t ω - v*t| / S.B t) ∂P) ≤ C

/-- The one-time spatial oscillation estimate at q = 1. -/
def Oscillation (μ : Measure AxisZ) (G : ℤ → AxisZ → ℝ) (C : ℝ) : Prop :=
  ∀ i : ℤ, ∀ m : ℕ, 1 ≤ m →
    ∃ Z : AxisZ → ℝ, Integrable Z μ ∧ (∫ X, Z X ∂μ) ≤ C*Real.sqrt m ∧
      ∀ᵐ X ∂μ, ∀ j ∈ siteWindow i m, |G j X - G i X| ≤ Z X

end TetrominoDeposition.Shells.Selected
