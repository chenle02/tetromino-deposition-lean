/-
Le Chen. Single-source positions near the end of a search. Book, Chapter 15 (L:fixed-count).
-/
module

public import TetrominoDeposition.Cell.IncrementSupplyTarget

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TetrominoDeposition.Cell

open Graphical IncrementSupply

universe u

namespace FixedCount

/-- N_r(h) for the search from y. Physical time s is t − r.
A site earns its place also at equality, regardless of other winners. -/
def sites (n : Counts) (b : Marks) (t s : Time) (y : ℤ) (h : ℝ) : Set ℤ :=
  {i : ℤ | ((rest n b t y - h : ℝ) : WithBot ℝ) ≤
    right n b t s y i + ((rest n b s i : ℝ) : WithBot ℝ)}

/-- The bound below includes almost sure finiteness of the set counted. -/
def count (n : Counts) (b : Marks) (t s : Time) (y : ℤ) (h : ℝ) : ℕ :=
  (sites n b t s y h).ncard

def moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (N : Ω → Counts)
    (M : Ω → Bits) (t s : Time) (y : ℤ) (j : ℕ) (h : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, (count (N ω) (marks (M ω)) t s y h : ℝ≥0∞) ^ j ∂μ

end FixedCount

open FixedCount

/-- E:fixed-count-good plus E:fixed-count-bad, including the short search
case. The dyadic allowances D·2^l kept in the sum are at least h. -/
def FixedCountRecursion (α : unitInterval) : Prop :=
  ∃ lam₀ ω P₀ : ℝ, 0 < lam₀ ∧ lam₀ < 1 ∧ 0 < ω ∧ ω < lam₀ / 2 ∧ 1 ≤ P₀ ∧
    ∀ P : ℝ, P₀ ≤ P → ∀ j : ℕ, ∃ A B D c H : ℝ,
      1 ≤ A ∧ 1 ≤ B ∧ 1 ≤ D ∧ 0 < c ∧ 1 ≤ H ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α μ N M →
        ∀ (t s : Time), s ≤ t → ∀ (y : ℤ) (h : ℝ), H ≤ h → (s : ℝ) ≤ 3 * h ^ P →
          let F := moment μ N M t s y
          F (j+1) h ≤
            ENNReal.ofReal (A * (1+h)^A * Real.exp (A * h^(1-lam₀))) * (1 + F j (B*h)) +
            ENNReal.ofReal A * ∑' l : ℕ, (if h ≤ D * 2^l then
              ENNReal.ofReal (Real.exp (-c * (2:ℝ)^((l:ℝ) * (1-ω)))) *
                F (j+1) (D * 2^l) else 0)

/-- E:fixed-count for every sufficiently large P. The exponent is fixed before enlarging P, as in
Chapter 15. Both endpoints are included. -/
def FixedCountBound (α : unitInterval) : Prop :=
  ∃ lam P₀ : ℝ, 0 < lam ∧ lam < 1 ∧ 1 ≤ P₀ ∧
    ∀ P : ℝ, P₀ ≤ P → ∃ C : ℕ → ℝ, ∀ j : ℕ, 1 ≤ j →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α μ N M →
        ∀ (t s : Time), s ≤ t → ∀ (y : ℤ) (h : ℝ), 1 ≤ h → (s : ℝ) ≤ 3 * h ^ P →
          (∀ᵐ w ∂μ, (sites (N w) (marks (M w)) t s y h).Finite) ∧
          moment μ N M t s y j h ≤ ENNReal.ofReal (C j * Real.exp (C j * h^(1-lam)))

/-- The induction and absorption at Chapter 15. -/
def FixedCountFromRecursion : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → FixedCountRecursion.{u} α → FixedCountBound.{u} α

end TetrominoDeposition.Cell
