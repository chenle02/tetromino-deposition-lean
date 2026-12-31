/-
Le Chen. The fixed-count table in the line scales. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ScaleAssembly.Target
public import TetrominoDeposition.Ring.ConditionalJoin.Target
public import TetrominoDeposition.Ring.ConditionalLow.Target

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function

namespace TetrominoDeposition.Ring

open Graphical

/-- The fixed-count input to T:rc-scales on every IID experiment.
The line hypotheses are those of the Poisson table and the vanishing
relative count error. -/
def FixedTable.{u} : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) →
    ∀ (B : ℝ → ℝ) (t₀ a b R F c : ℝ), Box.firstRatios B t₀ a R →
      a < b → b < 1/2 → (∀ s t, t₀ ≤ s → s ≤ t → B t / B s ≤ R * (t/s)^b) →
      0 < F → 0 < c → ∀ C p : ℝ, 0 < C → 0 < p →
      ∀ (δ t₁ : ℝ) (q : ℝ → ℝ), 0 < δ → (∀ D, 1 ≤ D → 0 < q D) →
      (∀ η : ℝ, 0 < η → ∃ s : ℝ, ∀ t : ℝ, s ≤ t → Real.sqrt t / (B t)^2 ≤ η) →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks α P N M →
        let v := Cell.velocity P N (Cell.marks ∘ M) 0
        Box.fullPenalty P N M v B t₀ F c → Box.fullJoin P N M v B 3 C p →
        Box.lineShortfall P N M v B δ t₁ q → ScaleAssembly.fixed.{u} α B

end TetrominoDeposition.Ring
