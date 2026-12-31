/-
Le Chen. The late upper bound on the fourth norm of the column and of the spatial mean. Book
L:rc-late, the upper half of E:rc-late, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.BlockReplace.Target
public import TetrominoDeposition.Ring.FreshIntervals.Target
public import TetrominoDeposition.Ring.FourthStep.Target

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Ring

open Graphical BlockReplace

/-- L:rc-late, the upper half of E:rc-late, conditional on the inputs at a supplied match B(T)² =
L, so that A = B(T). Start flat at t; the word is Returns.sliceWord on (t, u] and s = u − t ≥
T. The readout `some i` is the column i, `none` the spatial mean. L₀ and K come before the
space and serve every readout. The blocks, the resampling and the martingale differences stay
in the proof. -/
def LateUpper.{u} : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → InputsExist.{u} α ∧
    ∀ (B : ℝ → ℝ) (t₀ a b R F c : ℝ), Box.firstRatios B t₀ a R →
      a < b → b < 1/2 → (∀ s t, t₀ ≤ s → s ≤ t → B t / B s ≤ R * (t/s)^b) →
      0 < F → 0 < c → ∀ C p : ℝ, 0 < C → 0 < p →
      ∃ (L₀ : ℕ) (K : ℝ), 6 ≤ L₀ ∧ 0 < K ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks α P N M →
          let v := Cell.velocity P N (Cell.marks ∘ M) 0
          Box.fullPenalty P N M v B t₀ F c → Box.fullJoin P N M v B 3 C p →
          ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ T : ℝ, t₀ ≤ T → (B T)^2 = (L:ℝ) →
          ∀ t u : Time, t ≤ u →
            let s := (u:ℝ) - t
            T ≤ s →
            let H := fun ω => run (Returns.sliceWord L (N ω) (M ω) t u) 0
            ∀ z : Option (ZMod L),
              let X := fun ω => readout z (H ω)
              let X₀ := fun ω => X ω - ∫ ξ, X ξ ∂P
              MemLp X₀ 4 P ∧ lpNorm X₀ 4 P ≤ K * B T * Real.sqrt (s / T)

end TetrominoDeposition.Ring
