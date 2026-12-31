/-
Le Chen. Successful blocks and their spacings. Book, Chapter 7.
-/
module

public import TetrominoDeposition.Ring.ResetTarget
public import Mathlib.Probability.Distributions.Geometric

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ}

def resetChance (L : ℕ) (μ : Measure Mark) (g : Mark) : ℝ :=
  (μ.real {g} / (L : ℝ))^(2*L)

def testedBlock (z : ℕ → Letter L) (i : ℕ) : List (Letter L) :=
  List.ofFn (fun j : Fin (2*L) => z (i*(2*L) + j.val))

def Success (g : Mark) (z : ℕ → Letter L) (i : ℕ) : Prop :=
  testedBlock z i = resetWord L g

/-- Complete successive blocks, indexed from zero. The first gap includes
the first successful block. All spacings take values in the positive naturals. -/
def Regeneration.{u} : Prop :=
  ∀ (L : ℕ) [NeZero L] (μ : Measure Mark) [IsProbabilityMeasure μ], Admissible L μ →
    ∀ g, Cell.interacting g → 0 < μ.real {g} →
      ∃ p : unitInterval, (p : ℝ) = resetChance L μ g ∧ 0 < (p : ℝ) ∧ (p : ℝ) ≤ 3⁻¹ ^ 6 ∧
      ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
        (Z : S → ℕ → Letter L), IID P (letterLaw L μ) Z →
        (∀ n : ℕ, P.real {ω | ∀ i < n, ¬Success g (Z ω) i} = (1-(p : ℝ))^n) ∧
        ∃ G : S → ℕ → ℕ, IID P ((geometricMeasure p).map Nat.succ) G ∧
          ∀ᵐ ω ∂P, (∀ i, 0 < G ω i) ∧ ∀ k : ℕ,
            (Success g (Z ω) k ↔ ∃ m : ℕ, k+1 = ∑ i ∈ Finset.range (m+1), G ω i) ∧
            (Success g (Z ω) k → ∀ h : Surface L,
              relative (run ((List.range ((k+1)*(2*L))).map (Z ω)) h) =
                relative (run (resetWord L g) 0))

end TetrominoDeposition.Ring
