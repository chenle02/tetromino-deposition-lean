/-
Le Chen. Statements only: the time spent near a tie, summed over prices
of mass √α, in sticky units, and its bounds with constants common to all positive fractions.
Book, Chapter 19 (L:mix-space, L:mix-pair).
-/
module

public import TetrominoDeposition.Ages.StickyClock
public import TetrominoDeposition.Cell.IncrementSupplyTarget

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Mix

open Ages Graphical Cell

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- X_m = √α (H(0) - H(m)) at the sticky age T. The drift cancels. -/
def priceGap (T : ℝ) (m : ℕ) (ω : S) : ℝ := X.score 0 T 0 0 ω - X.score 0 T 0 m ω

/-- Θ = (E(1 + |X_m|)^(p+2))^(p/(p+2)). -/
def priceMoment (T : ℝ) (m p : ℕ) : ℝ :=
  (∫ ω, (1 + |priceGap X T m ω|) ^ (p+2) ∂X.law) ^ ((p:ℝ) / (p+2))

/-- The mass √α of the price √α a, times its weight (1 + |√α a|)^p. -/
def priceWeight (p : ℕ) (a : ℤ) : ℝ≥0∞ := ENNReal.ofReal (X.d * (1 + |X.d * a|) ^ p)

/-- Contact at the price √α a with the sticky allowance h. Here r is the sticky time left at the
cut, so the two searches have run for the sticky time T - r. -/
def touches (T r : ℝ) (m : ℕ) (a : ℤ) (h : ℝ) : Set S :=
  {ω | IncrementSupply.Contact (X.N ω) (marks (X.B ω)) (X.physical T) (X.physical r) m a (h / X.d)}

/-- The number of near winners at the cut, with the sticky allowance h. -/
def nearCount (T r : ℝ) (m : ℕ) (a : ℤ) (h : ℝ) (ω : S) : ℝ≥0∞ :=
  IncrementSupply.near (X.N ω) (marks (X.B ω)) (X.physical T) (X.physical r) m a (h / X.d)

/-- J(h) of L:mix-space: sticky time near a tie, summed over prices. -/
def touchTime (T : ℝ) (m p : ℕ) (h : ℝ) : ℝ≥0∞ :=
  ∑' a : ℤ, priceWeight X p a * ∫⁻ r in Ioc 0 T, X.law (touches X T r m a h)

/-- J*(h) of L:mix-space: the same, with the near winners counted. -/
def touchCount (T : ℝ) (m p : ℕ) (h : ℝ) : ℝ≥0∞ :=
  ∑' a : ℤ, priceWeight X p a *
    ∫⁻ r in Ioc 0 T, ∫⁻ ω, (touches X T r m a h).indicator (nearCount X T r m a h) ω ∂X.law

/-- E:mix-7. The price lies within h of X_m at a contact, and any events with this property cost
at most (2h + √α)(1 + h)^p Θ. The age is at least one in physical time. -/
def UniformPriceCount.{v} : Prop :=
  ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (T : ℝ), X.α ≤ T → ∀ m : ℕ, 1 ≤ m →
    (∀ᵐ ω ∂X.law, ∀ r : ℝ, r ≤ T → ∀ (a : ℤ) (h : ℝ),
      ω ∈ touches X T r m a h → |X.d * a - priceGap X T m ω| ≤ h) ∧
    ∀ p : ℕ, 1 ≤ priceMoment X T m p ∧
      ∀ h : ℝ, 0 ≤ h →
        (∀ E : ℤ → Set S, (∀ a, NullMeasurableSet (E a) X.law) →
          (∀ᵐ ω ∂X.law, ∀ a, ω ∈ E a → |X.d * a - priceGap X T m ω| ≤ h) →
          ∑' a, priceWeight X p a * X.law (E a) ≤
            ENNReal.ofReal ((2*h + X.d) * (1+h)^p * priceMoment X T m p)) ∧
        touchTime X T m p h ≤
          ENNReal.ofReal (T * ((2*h + X.d) * (1+h)^p * priceMoment X T m p))

/-- The recursion for J, from the replacement of clocks (L:mix-space and L:mix-a19). The sum runs
over the dyadic radii 2^l of the failed tests. All constants come before the fraction. -/
def UniformTouchRecursion.{v} : Prop :=
  ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ om : ℝ, 0 < om → om < η/4 → ∀ p : ℕ,
    ∃ A D c H : ℝ, 1 ≤ A ∧ 1 ≤ D ∧ 0 < c ∧ 1 ≤ H ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (T : ℝ), X.α ≤ T → ∀ m : ℕ, 1 ≤ m →
        ∀ h : ℝ, H ≤ h →
          touchTime X T m p h ≤
            ENNReal.ofReal (A * priceMoment X T m p * Real.exp (A * h^(1-η))) +
            ENNReal.ofReal A * ∑' l : ℕ, (if h ≤ D * 2^l then
              ENNReal.ofReal (Real.exp (-c * (2:ℝ)^((l:ℝ) * (1-om)))) *
                touchTime X T m p (D * 2^l) else 0)

/-- E:mix-5: the time near a tie has a bound that depends on neither the age, the distance nor
the fraction. -/
def UniformTouchTime.{v} : Prop :=
  ∃ (lam : ℝ) (C : ℕ → ℝ), 0 < lam ∧ lam < 1 ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (T : ℝ), X.α ≤ T → ∀ m : ℕ, 1 ≤ m →
      ∀ (p : ℕ) (h : ℝ), 1 ≤ h →
        touchTime X T m p h ≤
          ENNReal.ofReal (C p * priceMoment X T m p * Real.exp (C p * h ^ (1 - lam)))

/-- E:mix-32: the same bound with the near winners counted. -/
def UniformTouchCount.{v} : Prop :=
  ∃ (lam : ℝ) (C : ℕ → ℝ), 0 < lam ∧ lam < 1 ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (T : ℝ), X.α ≤ T → ∀ m : ℕ, 1 ≤ m →
      ∀ (p : ℕ) (h : ℝ), 1 ≤ h →
        touchCount X T m p h ≤
          ENNReal.ofReal (C p * priceMoment X T m p * Real.exp (C p * h ^ (1 - lam)))

end TetrominoDeposition.Mix
