/-
Le Chen. Separation of distant columns in a short final interval. Book L:rc-apart, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalJoin.Target
public import TetrominoDeposition.Ring.ConditionalLow.Target
public import TetrominoDeposition.Ring.Lift.RingLaw
public import TetrominoDeposition.Ring.SpreadTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Ring

open Graphical

attribute [local instance] Lift.wordSpace Lift.wordSingleton

/-- L:rc-apart with the full penalty, the join at D = 1 and line
shortfall. The input is independent of a word with the law of the
marked Poisson interval of duration r. Only its oscillation needs
a moment. The two arc lengths are in sites, with no rounding of L/3. -/
def Apart.{u} : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → InputsExist.{u} α ∧
    ∀ (B : ℝ → ℝ) (t₀ a R F c : ℝ), Box.firstRatios B t₀ a R → 0 < F → 0 < c →
    ∀ C p : ℝ, 0 < C → 0 < p →
    ∀ (δ t₁ : ℝ) (q : ℝ → ℝ), 0 < δ → (∀ D, 1 ≤ D → 0 < q D) →
    ∀ C₀ : ℝ, 0 ≤ C₀ →
    ∃ ℓ₀ : ℝ, 0 < ℓ₀ ∧ ℓ₀ ≤ 1 ∧
      ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ ℓ₀ →
      ∃ (L₀ : ℕ) (k : ℝ), 6 ≤ L₀ ∧ 0 < k ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks α P N M →
          let v := Cell.velocity P N (Cell.marks ∘ M) 0
          Box.fullPenalty P N M v B t₀ F c → Box.fullJoin P N M v B 1 C p →
          Box.lineShortfall P N M v B δ t₁ q →
          ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ T : ℝ, t₀ ≤ T → (B T)^2 = (L:ℝ) →
          ∀ r : Time, ℓ/2 ≤ (r:ℝ)/T → (r:ℝ)/T ≤ ℓ →
          ∀ (S : Type u) [MeasurableSpace S] (Q : Measure S) [IsProbabilityMeasure Q]
            (w : S → List (Letter L)) (h : S → Surface L),
            IdentDistrib w (fun ω => Lift.word L (N ω) (M ω) r) Q P →
            AEMeasurable h Q → IndepFun h w Q →
            let Z := fun ξ => peak (h ξ) - low (h ξ)
            Integrable Z Q → (∫ ξ, Z ξ ∂Q) ≤ C₀ * B T →
              let H := fun ξ => run (w ξ) (h ξ)
              ∀ x y : ZMod L, L ≤ 3 * min (y-x).val (x-y).val →
                let D := fun ξ => |H ξ x - H ξ y|
                Integrable D Q ∧ k * B T ≤ ∫ ξ, D ξ ∂Q

end TetrominoDeposition.Ring
