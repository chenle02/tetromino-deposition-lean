/-
Le Chen. Statement only: a contact with at least one failed local test,
over a family of tests at the dyadic radii, costs only the second term of
`UniformTouchSurgery`. Book, Chapter 19 (accounting for E:mix-22 in L:mix-a19).
-/
module

public import TetrominoDeposition.Mix.FailedTouchOffsetTarget

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Mix

open Graphical (Time)
open Ages (Diagram)

/-- The sum over the tests. At each dyadic radius 2^L there are finitely many tests, at most
K (2^L)^n. The test j sits at the site k + x j, where k is the change of colour at the cut r, and
its box ends v j below the cut. No radius is below ρ h, and at each fixed site a test of the
radius 2^L fails with probability at most K exp(-c₀ 2^(L(1-om))). The right side is the second
term of `UniformTouchSurgery`. The constants depend on om, ρ, K, c₀ and n alone. -/
def FailedTests.{v} : Prop :=
  ∀ om : ℝ, 0 < om → om < 1 → ∀ (ρ K c₀ : ℝ) (n : ℕ), 0 < ρ → 0 ≤ K → 0 < c₀ →
    ∃ A D c : ℝ, 1 ≤ A ∧ 1 ≤ D ∧ 0 < c ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (T : ℝ) (r : Time), 0 < r → (r : ℝ) ≤ T →
        ∀ m : ℕ, 1 ≤ m → ∀ (a : ℤ) (h : ℝ), 0 ≤ h →
          ∀ (ι : Type) (I : ℕ → Finset ι) (x : ι → ℤ) (v : ι → Time),
          (∀ L, ∀ j ∈ I L, ρ * h ≤ 2 ^ L ∧ v j ≤ r) →
          (∀ L, ((I L).card : ℝ) ≤ K * (2 ^ L) ^ n) →
          ∀ F : (L : ℕ) → ι → (i : ℤ) → Set (closeSites i ((2 ^ L : Time) : ℝ) → Time → ℕ × ℝ),
            (∀ L j i, MeasurableSet (F L j i)) →
            (∀ L, ∀ j ∈ I L, ∀ i, X.law.real (boxFails X (2 ^ L) (r - v j) (F L j) i) ≤
              K * Real.exp (-c₀ * (2:ℝ) ^ ((L:ℝ) * (1 - om)))) →
            X.law {ω | ω ∈ touches X T r m a h ∧ ∃ L, ∃ j ∈ I L,
                ω ∈ boxFails X (2 ^ L) (r - v j) (F L j) (touchCut X T r m a ω + x j)} ≤
              ENNReal.ofReal A * ∑' l : ℕ, (if h ≤ D * 2 ^ l then
                ENNReal.ofReal (Real.exp (-c * (2:ℝ) ^ ((l:ℝ) * (1 - om)))) *
                  X.law (touches X T r m a (D * 2 ^ l)) else 0)

/-- The only input is the statement for one test. -/
def FailedTestsSupply.{v} : Prop := FailedTouchOffset.{v} → FailedTests.{v}

end TetrominoDeposition.Mix
