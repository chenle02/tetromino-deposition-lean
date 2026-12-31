/-
Le Chen. L:word-projection, testing height against a pair of words. Book, Chapter 7. Statement
only.
-/
module

public import TetrominoDeposition.FiniteRing.SmallWordsTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory

namespace TetrominoDeposition.FiniteRing

open Graphical TetrominoDeposition.Ring

def tau : ℝ := 1 / 1024

/-- Probability of the ordered list in the prescribed anchor region.
The factor for the marks includes repetitions and their rules. -/
def wordProbability {L : ℕ} (μ : Measure Mark) (P : Finset (ZMod L))
    (fast : List (Letter L)) : ℝ :=
  Real.exp (-(P.card : ℝ) * tau) * tau ^ fast.length / (fast.length.factorial : ℝ) *
    (fast.map fun a => μ.real {a.2}).prod

/-- L:word-projection. There is one fixed-count rate for all stream
realizations and for every eligible pair, of any positive length. -/
def WordProjection.{u} : Prop :=
  ∀ (L : ℕ) [NeZero L] (μ : Measure Mark) [IsProbabilityMeasure μ],
    Admissible L μ → 0 < interactionMass μ →
      ∃ σ₂ : ℝ, 0 ≤ σ₂ ∧ HasVarianceRate.{u} L μ σ₂ ∧
        ∀ (fast slow : List (Letter L)) (S P : Finset (ZMod L)),
          WordPair fast slow S P →
          (∀ g, 0 < μ.real {g} → isolatedFrom fast slow P g) →
          (∀ a ∈ fast ++ slow, 0 < μ.real {a.2}) →
            wordProbability μ P fast / (312 * tau * (L : ℝ) ^ 2) ≤ σ₂

end TetrominoDeposition.FiniteRing
