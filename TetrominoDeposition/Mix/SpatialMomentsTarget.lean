/-
Le Chen. Second part, statements only: L:mix-a5, the moments of the
spatial increments at a positive fraction with constants that do not depend on the fraction.
Book, Chapter 19 (E:mix-6).
-/
module

public import TetrominoDeposition.Mix.PriceTarget
public import TetrominoDeposition.Mix.CoverMotionTarget

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TetrominoDeposition.Mix

open Ages

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- U_m at the price √α a: the mean of (X_m - √α a)₊ at the sticky age T. -/
def priceExcess (T : ℝ) (m : ℕ) (a : ℤ) : ℝ := ∫ ω, max (priceGap X T m ω - X.d * a) 0 ∂X.law

/-- First line of E:mix-6. The excess grows with the distance at every price, and its weighted
growth, with the mass √α for each price, is at most H Θ. -/
def UniformExcessWeights.{v} : Prop :=
  ∃ H : ℕ → ℝ, ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (T : ℝ), X.α ≤ T →
    ∀ m : ℕ, 1 ≤ m →
      (∀ a : ℤ, priceExcess X T m a ≤ priceExcess X T (m+1) a) ∧
      ∀ p : ℕ, ∑' a : ℤ, priceWeight X p a *
          ENNReal.ofReal (priceExcess X T (m+1) a - priceExcess X T m a) ≤
        ENNReal.ofReal (H p * priceMoment X T m p)

/-- E:mix-6 for the energy: one more site adds between zero and H to E X_m^2 / 2. -/
def UniformEnergyStep.{v} : Prop :=
  ∃ H : ℝ, ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (T : ℝ), X.α ≤ T →
    ∀ m : ℕ, 1 ≤ m →
      Integrable (fun ω => priceGap X T m ω ^ 2) X.law ∧
      0 ≤ (∫ ω, priceGap X T (m+1) ω ^ 2 ∂X.law) / 2 - (∫ ω, priceGap X T m ω ^ 2 ∂X.law) / 2 ∧
      (∫ ω, priceGap X T (m+1) ω ^ 2 ∂X.law) / 2 - (∫ ω, priceGap X T m ω ^ 2 ∂X.law) / 2 ≤ H

/-- E:mix-6 for the moments, between any two sites at the distance m: the q-th moment of the
sticky increment is at most L q m^(q/2). The constant depends on q alone. -/
def UniformSpatialMoments.{v} : Prop :=
  ∃ L : ℕ → ℝ, ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (T : ℝ), X.α ≤ T →
    ∀ (q : ℕ) (i : ℤ) (m : ℕ), 1 ≤ q → 1 ≤ m →
      Integrable (fun ω => |X.score 0 T 0 i ω - X.score 0 T 0 (i + m) ω| ^ q) X.law ∧
      ∫ ω, |X.score 0 T 0 i ω - X.score 0 T 0 (i + m) ω| ^ q ∂X.law ≤
        L q * (m:ℝ) ^ ((q:ℝ) / 2)

/-- L:mix-a5. The inputs are the spatial test of L:mix-cover, which gives the first bond and the
tests of the four bonds, the range that the redraw of a failed test needs, and E:mix-32. -/
def SpatialMomentsSupply.{v} : Prop :=
  UniformSpatialSlope.{v} → UniformRange.{v} → UniformTouchCount.{v} →
    UniformExcessWeights.{v} ∧ UniformEnergyStep.{v} ∧ UniformSpatialMoments.{v}

end TetrominoDeposition.Mix
