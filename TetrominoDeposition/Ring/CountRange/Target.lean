/-
Le Chen. The range at fixed count. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalArray.Target
public import TetrominoDeposition.Ring.PoissonEstimates.Target

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Ring

open Graphical

attribute [local instance] Lift.wordSpace Lift.wordSingleton

/-- L:rc-count-range under the hypotheses of `ConditionalArray`. The
moment bound is uniform in the count j and holds on every IID stream of
letters; the range at count j is the one in the premise of `FinalCount`.
The prefix law ties the stream to the word of the marked clocks. -/
def CountRange.{u} : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → InputsExist.{u} α ∧
    ∀ (B : ℝ → ℝ) (t₀ a b R F c : ℝ), Box.firstRatios B t₀ a R →
      a < b → b < 1/2 → (∀ s t, t₀ ≤ s → s ≤ t → B t / B s ≤ R * (t/s)^b) →
      0 < F → 0 < c → ∀ C p : ℝ, 0 < C → 0 < p →
      ∀ q : ℝ, 1 ≤ q → ∃ (L₀ : ℕ) (K : ℝ), 6 ≤ L₀ ∧ 0 < K ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks α P N M →
          let v := Cell.velocity P N (Cell.marks ∘ M) 0
          Box.fullPenalty P N M v B t₀ F c → Box.fullJoin P N M v B 3 C p →
          ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ T : ℝ, t₀ ≤ T → (B T)^2 = (L:ℝ) →
          (∀ r : Time, PoissonEstimates.prefixLaw α P (fun ω => Lift.word L (N ω) (M ω) r) r) →
          ∀ (S : Type u) [MeasurableSpace S] (Q : Measure S) [IsProbabilityMeasure Q]
            (Z : S → Stream L), IID Q (letterLaw L (Cell.cellLaw α)) Z →
            ∀ j : ℕ,
              let G := fun ξ => peak (height (Z ξ) j) - low (height (Z ξ) j)
              let e := ENNReal.ofReal q
              Measurable G ∧ MemLp G e Q ∧ lpNorm G e Q ≤ K * B T

end TetrominoDeposition.Ring
