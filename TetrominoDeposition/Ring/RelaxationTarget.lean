/-
Le Chen. Width convergence at launch counts and Poisson times. Book, Chapter 7.
-/
module

public import TetrominoDeposition.Ring.InvariantTarget
public import TetrominoDeposition.Ring.RenewalTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} [NeZero L]

def saturated (π : Measure (Surface L)) := ∫ h, widthSq h ∂π

/-- Starting from zero, with a specified positive interacting atom.
The power with denominator two is the nonnegative square root. -/
def WidthConvergence.{u} : Prop :=
  ∀ (L : ℕ) [NeZero L] (μ : Measure Mark) [IsProbabilityMeasure μ], Admissible L μ →
    ∀ π : Measure (Surface L), Stationary μ π →
      ∀ g, Cell.interacting g → 0 < μ.real {g} →
        let ρ := resetChance L μ g
        ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
          (Z : S → Stream L), IID P (letterLaw L μ) Z →
          (∀ n, |(∫ ω, widthSq (height (Z ω) n) ∂P) - saturated π| ≤
            2 * rangeBound L μ * Real.sqrt ((1-ρ)^(n/(2*L)))) ∧
          ∀ (N : S → ℕ), Measurable N → IndepFun N Z P →
            ∀ t : Time, HasLaw N (poissonMeasure (L*t)) P →
              |(∫ ω, widthSq (height (Z ω) (N ω)) ∂P) - saturated π| ≤
                4 * rangeBound L μ * Real.exp (-ρ * t / 4)

end TetrominoDeposition.Ring
