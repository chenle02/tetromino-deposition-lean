/-
Le Chen. Statement only: L:mix-n-39, the finite string of ages without
excess displacement, with constants common to all fractions 0 < α ≤ 1. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.ScaleTarget

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix

open Ages (Diagram)

section OneDiagram

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- The event of E:mix-n-39-2 on the interval (e, e+t]. Some path starts, read backwards, at a site
y within D A² of the centre z, has a score of at least t g - M A, and ends at a site x farther than
(1+ξ) A² to the right of y. The displacement x - y has a sign. -/
def excessOn (e t A M D ξ z : ℝ) : Set S :=
  {ω | ∃ (x y : ℤ) (q : ℝ), X.HasScore e t 0 x y ω q ∧ |(y:ℝ) - z| ≤ D * A ^ 2 ∧
    -(M * A) ≤ q - t * X.speed 0 ∧ (1 + ξ) * A ^ 2 < (x:ℝ) - y}

/-- E:mix-n-39-3 at the age t with scale A: for r and p in [1/L, L] both ratios lie between 1 - δ
and 1/(1 - δ). The first compares the scales at the ages r t and t, the second is the gain of the
speed at the slope p/A. -/
def SlowAt (t A L δ : ℝ) : Prop :=
  (∀ r B : ℝ, 1 / L ≤ r → r ≤ L → IsScale X (r * t) B →
    1 - δ ≤ B ^ 2 / (r * A ^ 2) ∧ B ^ 2 / (r * A ^ 2) ≤ 1 / (1 - δ)) ∧
  ∀ p : ℝ, 1 / L ≤ p → p ≤ L →
    1 - δ ≤ t * (X.speed (p / A) - X.speed 0) / (p * A) ∧
    t * (X.speed (p / A) - X.speed 0) / (p * A) ≤ 1 / (1 - δ)

end OneDiagram

/-- **L:mix-n-39.** The window D, the loss M, the excess ξ, the probability ε, the number of
quarterings m and the range L come first. Then S, J and δ₀ are chosen, before the space and the
fraction. If the ratio A²/s loses at most the factor 1 - δ from s to J s, with 0 < δ ≤ δ₀, then one
age T serves for all ages T/4^l with l ≤ m. The bound holds on every interval of that length and at
every centre. -/
def UniformExcess.{v} : Prop :=
  ∀ (D M ξ ε L : ℝ) (m : ℕ), 0 < D → 0 < M → 0 < ξ → ξ ≤ 1 → 0 < ε → ε ≤ 1 → 2 ≤ L →
    ∃ S₀ J δ₀ : ℝ, 1 ≤ S₀ ∧ 1 < J ∧ 0 < δ₀ ∧ δ₀ ≤ ε / 2 ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (δ s A B : ℝ), 0 < δ → δ ≤ δ₀ →
        S₀ ≤ s → IsScale X s A → IsScale X (J * s) B →
        (1 - δ) * (A ^ 2 / s) ≤ B ^ 2 / (J * s) →
        ∃ T : ℝ, ∀ l : ℕ, l ≤ m →
          2 * L ^ 2 * s ≤ T / 4 ^ l ∧ T / 4 ^ l ≤ J * s / (2 * L ^ 2) ∧
          ∀ a : ℝ, IsScale X (T / 4 ^ l) a →
            (∀ e z : ℝ, 0 ≤ e → X.law.real (excessOn X e (T / 4 ^ l) a M D ξ z) ≤ ε) ∧
            SlowAt X (T / 4 ^ l) a L δ

end TetrominoDeposition.Mix
