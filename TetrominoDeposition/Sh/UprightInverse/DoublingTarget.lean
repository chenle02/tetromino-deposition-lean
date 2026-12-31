/-
Le Chen. T:sh-order, I9c internal interface. Strict doubling from the shortfall search,
Chapter 20. Modelled on SQ1 Q11 Duration/Doubling.lean. No added input to UprightComparison.
-/
module

public import TetrominoDeposition.Sh.UprightInverseTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Sh.Upright.Inverse

open Graphical

universe u

/-- Precisely the clock-dependent part of Preliminary, before deriving a lower power. -/
def Heights (B : ℝ → ℝ) (c C t₀ : ℝ) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N → ∀ t : Time, t₀ ≤ (t : ℝ) →
      let F := field N t 0 0
      let L := ∫ ω, |F ω - ∫ w, F w ∂P| ∂P
      MemLp F 2 P ∧ c * B t ≤ L ∧ L ≤ C * B t ∧
        c * B t ≤ √(variance F P) ∧ √(variance F P) ≤ C * B t

/-- A single dilation works for every sufficiently large real age.
The lower ratio bound is derived separately by iteration. -/
def StrictDoubling : Prop :=
  FlatMoments.{u} → ∀ g B : ℝ → ℝ, Speed.{u} g → Cell.PhysicalScaleProps g B →
    FixedTails.{u} (g 0) B →
    ∀ c C t₀ : ℝ, 0 < c → 0 < C → 1 ≤ t₀ → Heights.{u} B c C t₀ →
      ∃ J t₁ : ℝ, 1 < J ∧ 1 ≤ t₁ ∧ ∀ s : ℝ, t₁ ≤ s → 2 * B s < B (J*s)

end TetrominoDeposition.Sh.Upright.Inverse
