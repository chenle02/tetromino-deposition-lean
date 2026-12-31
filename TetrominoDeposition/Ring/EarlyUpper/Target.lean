/-
Le Chen. The early upper bound on the fourth norm of the spatial mean. Book L:rc-early,
Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalReturn.Target

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Ring

open Graphical Lift

/-- L:rc-early, Step 2 (the upper half of the second line of E:rc-early),
conditional on the inputs of L:rc-return at D = 1. Start flat at the lower
cut: the word is EarlyLower's sliceWord, unfolded. W = B(s)². The mean is
centred at its expectation. S is taken large, so that W ≥ 1 by the first
ratios. The colouring of the book stays in the proof. -/
def EarlyUpper.{u} : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → InputsExist.{u} α ∧
    ∀ (B : ℝ → ℝ) (t₀ a R A c : ℝ), Box.firstRatios B t₀ a R → 0 < A → 0 < c →
    ∀ C p : ℝ, 0 < C → 0 < p →
    ∃ S K : ℝ, t₀ ≤ S ∧ 0 < K ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks α P N M →
        let v := Cell.velocity P N (Cell.marks ∘ M) 0
        Box.fullPenalty P N M v B t₀ A c → Box.fullJoin P N M v B 1 C p →
        ∀ (L : ℕ) [NeZero L], 3 ≤ L → ∀ t u : Time, t ≤ u →
          let s := (u:ℝ) - t
          let b := B s
          S ≤ s → b^2 ≤ (L:ℝ) →
            let H := fun ω => run ((word L (N ω) (M ω) u).drop (total (sites L (N ω)) t)) 0
            let Y := mean ∘ H
            let Y₀ := fun ω => Y ω - ∫ ξ, Y ξ ∂P
            MemLp Y₀ 4 P ∧ lpNorm Y₀ 4 P ≤ K * b^2 / Real.sqrt (L:ℝ)

end TetrominoDeposition.Ring
