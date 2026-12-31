/-
Le Chen. Early Poisson variance lower bounds and the column fourth norm. Book L:rc-early,
Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ShiftLow.Target
public import TetrominoDeposition.Ring.ConditionalReturn.Target

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Ring

open Graphical

/-- L:rc-early, Step 1, conditional on first ratios, the full penalty,
the line join at D = 1 and line shortfall. Start flat at the lower cut.
Both fourth norms are centred at the respective expectations. The
quantitative upper bound on the mean's fourth norm belongs to Step 2. -/
def EarlyLower.{u} : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → InputsExist.{u} α ∧
    ∀ (B : ℝ → ℝ) (t₀ a R A c : ℝ), Box.firstRatios B t₀ a R → 0 < A → 0 < c →
    ∀ C p : ℝ, 0 < C → 0 < p →
    ∀ (δ t₁ : ℝ) (q : ℝ → ℝ), 0 < δ → (∀ D, 1 ≤ D → 0 < q D) →
    ∃ S k K : ℝ, t₀ ≤ S ∧ 0 < k ∧ 0 < K ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks α P N M →
        let v := Cell.velocity P N (Cell.marks ∘ M) 0
        Box.fullPenalty P N M v B t₀ A c → Box.fullJoin P N M v B 1 C p →
        Box.lineShortfall P N M v B δ t₁ q →
        ∀ (L : ℕ) [NeZero L], 6 ≤ L → ∀ t u : Time, t ≤ u →
          let s := (u:ℝ) - t
          let b := B s
          S ≤ s → b^2 ≤ (L:ℝ) →
            let H := fun ω => run (Returns.sliceWord L (N ω) (M ω) t u) 0
            let X := fun ω => H ω 0
            let Y := mean ∘ H
            let X₀ := fun ω => X ω - ∫ ξ, X ξ ∂P
            let Y₀ := fun ω => Y ω - ∫ ξ, Y ξ ∂P
            Measurable H ∧ MemLp X 4 P ∧ MemLp Y 4 P ∧ MemLp X₀ 4 P ∧ MemLp Y₀ 4 P ∧
              k * b ≤ Real.sqrt (variance X P) ∧
              Real.sqrt (variance X P) ≤ lpNorm X₀ 4 P ∧ lpNorm X₀ 4 P ≤ K * b ∧
              k * b^2 / Real.sqrt (L:ℝ) ≤ Real.sqrt (variance Y P) ∧
              Real.sqrt (variance Y P) ≤ lpNorm Y₀ 4 P

end TetrominoDeposition.Ring
