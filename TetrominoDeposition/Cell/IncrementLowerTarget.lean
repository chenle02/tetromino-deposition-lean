/-
Le Chen. Eventual lower second moments of flat increments. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.StationaryMomentsTarget
public import TetrominoDeposition.Cell.MeetingTarget
public import TetrominoDeposition.Cell.PriceMomentsTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Cell

open Graphical

universe u

/-- E:fixed-save in physical time at the origin, with flat initial data.
The exponent, factor and threshold may depend on the positive fraction. -/
def IncrementSave (α : unitInterval) : Prop :=
  ∃ δ C t₀ : ℝ, 0 < δ ∧ 0 < C ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B →
      ∀ t : Time, t₀ ≤ (t : ℝ) →
        variance (scoreFromZero N (marks ∘ B) .output 0 0 t) P ≤ C * (t : ℝ) ^ (1 - δ)

/-- L:fixed-prices for all integer prices together and error 1/8.
An ancestor shared at the middle cut under left-first priorities suffices
for an early meeting of the two maximizing paths. -/
def IncrementPrices (α : unitInterval) : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B →
      ∀ t : Time, 2 ≤ (t : ℝ) → ∀ n : ℕ, 1 ≤ n →
        let H := fun ω => ((N ω, B ω), fun _ : ℤ × ℕ => false)
        c * (P.real {ω | ancestor 0 (t/2) t (H ω) 0 = ancestor 0 (t/2) t (H ω) n} - 1/8) ≤
          ∑' a : ℤ, Competition.tieCost P N B t n a

/-- The lower input of StationaryMomentsSupply on the same diagram.
Its positive constant precedes the distance and its cutoff may depend on it. -/
def IncrementLowerSupply : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (X : Ages.Diagram Ω),
    IncrementSave.{u} X.α → IncrementPrices.{u} X.α → FlatIncrementLower X

end TetrominoDeposition.Cell
