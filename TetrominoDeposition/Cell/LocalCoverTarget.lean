/-
Le Chen. Comparing spatial differences at two ages, with local tests, and the local cover of a
large spatial difference. Book, Chapter 15 (L:power-local-cover, L:power-spatial-tail) and
Chapter 14 (L:power-spatial). Statement only.
-/
module

public import TetrominoDeposition.Cell.IncrementPricesTarget
public import TetrominoDeposition.Cell.FreshTarget

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Cell

open Graphical

universe u

namespace SpatialTest

/-- Sites within R of i, times in (t-l, t]. -/
def box (t l : Time) (i : ℤ) (R : ℝ) : Tag → Set Time :=
  fun p => {v | |(p.1:ℝ) - i| ≤ R ∧ v ∈ Ioc (t-l) t}

/-- A test on fields that reads only the launches in the region A. It is
chosen without reference to a probability space. -/
def IsLocal (A : Tag → Set Time) (F : Set ClockField) : Prop :=
  ∃ D : Set (Observation → ℕ), MeasurableSet D ∧ F = region A ⁻¹' D

/-- The height at (i,t) of the run started at time t-l from the line of
slope u. Runs of different ages share their recent launches. -/
def run (n : Counts) (b : Bits) (t l : Time) (u : ℝ) (i : ℤ) : ℝ :=
  flow realStep n (marks b) (t-l) (initialLine u) t i

/-- The increment over the bond (i,i+1). -/
def slopeAt (n : Counts) (b : Bits) (t l : Time) (u : ℝ) (i : ℤ) : ℝ :=
  run n b t l u (i+1) - run n b t l u i

def secant (v : ℝ → ℝ) (x y : ℝ) : ℝ := (v y - v x) / (y - x)

/-- The scale of the j-th test. -/
def scaleAt (Y A : ℝ) (j : ℕ) : ℝ := Y * A^j

end SpatialTest

open SpatialTest IncrementSupply

/-- The comparison of Chapter 15 for any two ages, l₁ at the lower slope and l₂ at the upper one,
on the slope band [-1/2,1/2]. With S the smaller and T the larger age, a failure of the order
lies in one test that reads the last T units within C T of the bond. The constants depend only
on the fraction. The test does not depend on the realization. -/
def SpatialComparison (α : unitInterval) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (t l₁ l₂ : Time), let S := min l₁ l₂; let T := max l₁ l₂
    1 ≤ S → T ≤ t → ∀ (i : ℤ) (w β z : ℝ), -(1/2) ≤ w → w < β → β < z → z ≤ 1/2 →
    ∀ Δ : ℝ, 0 < Δ → Δ ≤ 1 →
      ∃ F : Set ClockField, IsLocal (box t T i (C * T)) F ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B →
          let v := velocity P N (marks ∘ B)
          Δ ≤ min (β - w) (z - β) * (secant v β z - secant v w β) →
            (∀ᵐ ω ∂P, slopeAt (N ω) (B ω) t l₂ z i < slopeAt (N ω) (B ω) t l₁ w i →
              fieldOf (N ω) (B ω) ∈ F) ∧
            P.real {ω | fieldOf (N ω) (B ω) ∈ F} ≤
              C * (1+(S:ℝ))^2 * Real.exp (-(c * (S:ℝ)^2 * Δ^2 / T))

/-- L:power-local-cover, Chapter 15, for the flat height at every age. The power D is chosen
before om; the remaining constants before the age, the site, the distance, the allowance and
the clock space. The j-th test reads the last C S units within C S of i, where S = (n+x) A^j. -/
def LocalCover (α : unitInterval) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ om : ℝ, 0 < om → om < 1 → ∃ A C c : ℝ, 1 < A ∧ 0 < C ∧ 0 < c ∧
    ∀ (s : Time) (i : ℤ) (n : ℕ), 1 ≤ n → ∀ b x : ℝ, 0 < b → b ≤ 1 → 0 ≤ x →
      let S := scaleAt (n+x) A
      ∃ F : ℕ → Set ClockField, (∀ j, IsLocal (box s (C * S j).toNNReal i (C * S j)) (F j)) ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B →
          (∀ᵐ ω ∂P, b*n + x < |rest (N ω) (marks (B ω)) s (i+n) - rest (N ω) (marks (B ω)) s i| →
            ∃ j, fieldOf (N ω) (B ω) ∈ F j) ∧
          ∀ j, P.real {ω | fieldOf (N ω) (B ω) ∈ F j} ≤
            C * (1 + S j)^C * Real.exp (-(c * b^D * S j * A^(-((j:ℝ)*om))))

/-- The comparison needs no slope bounds. -/
def ComparisonSupply : Prop := ∀ α : unitInterval, 0 < (α:ℝ) → SpatialComparison.{u} α

/-- The slope bounds enter only in the choice of the list of comparisons. -/
def CoverFromComparison : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) → PriceSlopes.{u} α → SpatialComparison.{u} α → LocalCover.{u} α

/-- L:power-spatial-tail at distance one, as moments. -/
def BondFromCover : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) → LocalCover.{u} α → FirstBond.{u} α

end TetrominoDeposition.Cell
