/-
Le Chen. Width controlled by half the range on both clocks. Book, Chapter 7.
-/
module

public import TetrominoDeposition.Ring.Peak

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} [NeZero L]

def low (h : Surface L) := Finset.univ.inf' Finset.univ_nonempty h
def halfRange (h : Surface L) : ℝ := (peak h - low h) / 2

def interactionMass (μ : Measure Mark) : ℝ := μ.real {g | Cell.interacting g}

def rangeBound (L : ℕ) (μ : Measure Mark) : ℝ :=
  10^6 * ((L : ℝ) / interactionMass μ)^2

variable {Ω : Type*} [MeasurableSpace Ω]

def Spread (μ : Measure Mark) (P : Measure Ω) (H : Ω → Surface L) : Prop :=
  Integrable (widthSq ∘ H) P ∧ Integrable (fun ω => halfRange (H ω)^2) P ∧
  (∫ ω, widthSq (H ω) ∂P) ≤ (∫ ω, halfRange (H ω)^2 ∂P) ∧
    (∫ ω, halfRange (H ω)^2 ∂P) ≤ rangeBound L μ

/-- At each fixed count, and at every independent Poisson count.
The latter law includes the count read by ModelAndClocks. -/
def RingSpread.{u} : Prop :=
  ∀ (L : ℕ) [NeZero L] (μ : Measure Mark) [IsProbabilityMeasure μ], Admissible L μ →
    0 < interactionMass μ →
      (∀ h : Surface L, widthSq h ≤ halfRange h ^ 2) ∧
      ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
        (Z : S → ℕ → Letter L), IID P (letterLaw L μ) Z →
        (∀ n, Spread μ P (fun ω => height (Z ω) n)) ∧
        ∀ (N : S → ℕ), Measurable N → IndepFun N Z P →
          ∀ t : Time, HasLaw N (poissonMeasure (L*t)) P →
            Spread μ P (fun ω => height (Z ω) (N ω))

end TetrominoDeposition.Ring
