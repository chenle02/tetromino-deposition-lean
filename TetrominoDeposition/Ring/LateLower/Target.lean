/-
Le Chen. Late Poisson variance lower bounds for a column and the mean. Book L:rc-late, Chapter
17.
-/
module

public import TetrominoDeposition.Ring.ConditionalArray.Target
public import TetrominoDeposition.Ring.ConditionalLow.Target

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Ring

open Graphical Lift

/-- The lower half of L:rc-late, conditional on the inputs of
ConditionalArray and line shortfall. Start flat at the lower cut.
The two standard deviations use the same marked window and the same
positive factor at every match, including duration exactly T. -/
def LateLower.{u} : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → InputsExist.{u} α ∧
    ∀ (B : ℝ → ℝ) (t₀ a b R F c : ℝ), Box.firstRatios B t₀ a R →
      a < b → b < 1/2 → (∀ s t, t₀ ≤ s → s ≤ t → B t / B s ≤ R * (t/s)^b) →
      0 < F → 0 < c → ∀ C p : ℝ, 0 < C → 0 < p →
      ∀ (δ t₁ : ℝ) (q : ℝ → ℝ), 0 < δ → (∀ D, 1 ≤ D → 0 < q D) →
      ∃ (L₀ : ℕ) (k : ℝ), 6 ≤ L₀ ∧ 0 < k ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks α P N M →
          let v := Cell.velocity P N (Cell.marks ∘ M) 0
          Box.fullPenalty P N M v B t₀ F c → Box.fullJoin P N M v B 3 C p →
          Box.lineShortfall P N M v B δ t₁ q →
          ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ T : ℝ, t₀ ≤ T → (B T)^2 = (L:ℝ) →
          ∀ t u : Time, t ≤ u →
            let s := (u:ℝ) - t
            let A := B T
            T ≤ s →
              let H := fun ω => run ((word L (N ω) (M ω) u).drop (total (sites L (N ω)) t)) 0
              let X := fun ω => H ω 0
              let Y := mean ∘ H
              Measurable H ∧ MemLp X 2 P ∧ MemLp Y 2 P ∧
                k * A * Real.sqrt (s/T) ≤ Real.sqrt (variance X P) ∧
                k * A * Real.sqrt (s/T) ≤ Real.sqrt (variance Y P)

end TetrominoDeposition.Ring
