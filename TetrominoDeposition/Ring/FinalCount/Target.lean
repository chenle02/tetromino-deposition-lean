/-
Le Chen. Separation at fixed count by a short final interval. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.Apart.Target
public import TetrominoDeposition.Ring.PoissonEstimates.Target

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Ring

open Graphical

attribute [local instance] Lift.wordSpace Lift.wordSingleton

/-- For every positive time fraction and a uniform bound on the expected
input range, the same lower constant works on every IID stream.
The count noise must be negligible at every large match. -/
def FinalCount.{u} : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → InputsExist.{u} α ∧
    ∀ (B : ℝ → ℝ) (t₀ a R F c : ℝ), Box.firstRatios B t₀ a R → 0 < F → 0 < c →
    ∀ C p : ℝ, 0 < C → 0 < p →
    ∀ (δ t₁ : ℝ) (q : ℝ → ℝ), 0 < δ → (∀ D, 1 ≤ D → 0 < q D) →
    (∀ η : ℝ, 0 < η → ∃ L₁ : ℕ, ∀ L : ℕ, L₁ ≤ L → ∀ T : ℝ,
      t₀ ≤ T → (B T)^2 = (L:ℝ) → Real.sqrt T / L ≤ η) →
    ∀ C₀ ε : ℝ, 0 ≤ C₀ → 0 < ε →
    ∃ (L₀ : ℕ) (k : ℝ), 6 ≤ L₀ ∧ 0 < k ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks α P N M →
        let v := Cell.velocity P N (Cell.marks ∘ M) 0
        Box.fullPenalty P N M v B t₀ F c → Box.fullJoin P N M v B 1 C p →
        Box.lineShortfall P N M v B δ t₁ q →
        ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ T : ℝ, t₀ ≤ T → (B T)^2 = (L:ℝ) →
        (∀ r : Time, PoissonEstimates.prefixLaw α P (fun ω => Lift.word L (N ω) (M ω) r) r) →
        ∀ (S : Type u) [MeasurableSpace S] (Q : Measure S) [IsProbabilityMeasure Q]
          (Z : S → Stream L), IID Q (letterLaw L (Cell.cellLaw α)) Z →
          let H := fun j ξ => height (Z ξ) j
          (∀ j : ℕ, let G := fun ξ => peak (H j ξ) - low (H j ξ)
            Integrable G Q ∧ (∫ ξ, G ξ ∂Q) ≤ C₀ * B T) →
          ∀ n : ℕ, ε * T ≤ (n:ℝ) / L →
          ∀ x y : ZMod L, L ≤ 3 * min (y-x).val (x-y).val →
            let D := fun ξ => |H n ξ x - H n ξ y|
            Integrable D Q ∧ k * B T ≤ ∫ ξ, D ξ ∂Q

end TetrominoDeposition.Ring
