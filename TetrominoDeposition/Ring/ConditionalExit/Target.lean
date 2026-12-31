/-
Le Chen. A distant visit on the line or in a lift of the ring. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalBox.Target
public import TetrominoDeposition.Ring.Lift.Target

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Ring

open Graphical Lift

/-- All integer lifts within W of the centre, including the boundary. -/
def exitStarts (z W : ℝ) : List ℤ :=
  (Finset.Icc ⌈z - W⌉ ⌊z + W⌋).toList

/-- L:rc-exit with the two line inputs of L:rc-box. The visit threshold
is inclusive. The centred reward must strictly exceed −c₀ d B. The same
constants work at every centre and every ring width at least three. -/
def ConditionalExit.{u} : Prop :=
  (∀ (z W : ℝ) (x : ℤ), x ∈ exitStarts z W ↔ |(x : ℝ) - z| ≤ W) ∧
  ∀ α : unitInterval, 0 < (α : ℝ) → InputsExist.{u} α ∧
    ∀ (B : ℝ → ℝ) (t₀ a R A c : ℝ), Box.firstRatios B t₀ a R → 0 < A → 0 < c →
    ∃ c₀ c₁ C d₀ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧ 0 < C ∧ 1 ≤ d₀ ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks α P N M →
        let v := Cell.velocity P N (Cell.marks ∘ M) 0
        Box.fullPenalty P N M v B t₀ A c →
        ∀ s : Time, t₀ ≤ (s : ℝ) → ∀ z d : ℝ, d₀ ≤ d →
          let b := B (s : ℝ)
          let test : Visit := (exitStarts z (b^2), z, d*b^2)
          let h := v * (s : ℝ) - c₀*d*b
          let F := {ω | onLine s test h (N ω) (M ω)}
          NullMeasurableSet F P ∧ P.real F ≤ C * Real.exp (-(c₁*d)) ∧
            ∀ (L : ℕ) [NeZero L], 3 ≤ L →
              let G := {ω | onRing L s test h (N ω) (M ω)}
              MeasurableSet G ∧ P.real G ≤ P.real F

end TetrominoDeposition.Ring
