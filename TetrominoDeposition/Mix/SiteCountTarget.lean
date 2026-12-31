/-
Le Chen. Units B3 and B4 of plan (c), statements only: the two inputs of the position count
E:mix-32 beside the time near a tie. Book, Chapter 19 (E:mix-28) and the part far from the
final age in the proof of L:mix-pair.
-/
module

public import TetrominoDeposition.Mix.PriceTarget
public import TetrominoDeposition.Cell.FixedCountTarget

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Mix

open Ages Graphical Cell

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- E N^j: N counts the sites at the cut on paths from the single source y within the sticky
height h of its best score. Here r is the sticky time left at the cut. -/
def winnerMoment (T r : ℝ) (y : ℤ) (j : ℕ) (h : ℝ) : ℝ≥0∞ :=
  FixedCount.moment X.law X.N X.B (X.physical T) (X.physical r) y j (h / X.d)

/-- The part of J*(h) with more than 3h^P of sticky time left at the cut. -/
def lateCount (T : ℝ) (m p : ℕ) (h P : ℝ) : ℝ≥0∞ :=
  ∑' a : ℤ, priceWeight X p a * ∫⁻ r in Ioc (3 * h^P) T,
    ∫⁻ ω, (touches X T r m a h).indicator (nearCount X T r m a h) ω ∂X.law

/-- E:mix-28, for every large power P: the moments of the number of near winners of one source,
near the final age. All constants come before the fraction. -/
def UniformWinnerCount.{v} : Prop :=
  ∃ lam P₀ : ℝ, 0 < lam ∧ lam < 1 ∧ 1 ≤ P₀ ∧ ∀ P : ℝ, P₀ ≤ P → ∃ C : ℕ → ℝ, ∀ j : ℕ, 1 ≤ j →
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (T r : ℝ), X.α ≤ T → 0 ≤ r → r ≤ T →
      ∀ (y : ℤ) (h : ℝ), 1 ≤ h → r ≤ 3 * h^P →
        winnerMoment X T r y j h ≤ ENNReal.ofReal (C j * Real.exp (C j * h^(1-lam)))

/-- The recursion for J* away from the final age: the sites near the cut and the successful
replacements cost J at a larger allowance, the failures cost J* at dyadic allowances. All
constants come before the fraction. -/
def UniformLateRecursion.{v} : Prop :=
  ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ om : ℝ, 0 < om → om < η/10 →
    ∃ P₀ : ℝ, 1 ≤ P₀ ∧ ∀ P : ℝ, P₀ ≤ P → ∀ p : ℕ, ∃ A B D c H : ℝ,
      1 ≤ A ∧ 1 ≤ B ∧ 1 ≤ D ∧ 0 < c ∧ 1 ≤ H ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (T : ℝ), X.α ≤ T → ∀ m : ℕ, 1 ≤ m →
        ∀ h : ℝ, H ≤ h →
          lateCount X T m p h P ≤
            ENNReal.ofReal (A * Real.exp (A * h^(1-η))) * touchTime X T m p (B*h) +
            ENNReal.ofReal A * ∑' l : ℕ, (if h ≤ D * 2^l then
              ENNReal.ofReal (Real.exp (-c * (2:ℝ)^((l:ℝ) * (1-om)))) *
                touchCount X T m p (D * 2^l) else 0)

end TetrominoDeposition.Mix
