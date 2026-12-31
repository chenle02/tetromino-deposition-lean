/-
Le Chen. The upper bound on the speed loss of the ring. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalReturn.Target
public import TetrominoDeposition.Ring.SpeedTarget

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Ring

open Graphical

/-- The first half of P:rc-speed, v − v_L ≤ CA/T, conditional on the inputs of L:rc-return at D =
1. T is any duration with B(T)² = L, so A = B(T) = √L; the match enters only when T is
specialized. K precedes the width, T and every clock realization. The ring speed is L times
the launch speed. -/
def UpperLoss.{u} : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → InputsExist.{u} α ∧
    ∀ (B : ℝ → ℝ) (t₀ a R A c : ℝ), Box.firstRatios B t₀ a R → 0 < A → 0 < c →
    ∀ C p : ℝ, 0 < C → 0 < p →
    ∃ K : ℝ, 0 < K ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks α P N M →
        let v := Cell.velocity P N (Cell.marks ∘ M) 0
        Box.fullPenalty P N M v B t₀ A c → Box.fullJoin P N M v B 1 C p →
        ∀ (L : ℕ) [NeZero L], 3 ≤ L → ∀ T : ℝ, t₀ ≤ T → (B T)^2 = (L:ℝ) →
          v - (L:ℝ) * launchSpeed L (Cell.cellLaw α) ≤ K * Real.sqrt (L:ℝ) / T

end TetrominoDeposition.Ring
