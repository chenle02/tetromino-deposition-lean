/-
Le Chen. Statements only: the dyadic argument L:mix-doubling with the
constants of E:mix-16, the response of P:mix-c6 and P:mix-u-r with one walk variance for each
fraction, and their conclusions A³ ~ s, K(u) ~ u² and the order of the flat fluctuation, with
constants common to all fractions 0 < α ≤ 1. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.ResponseTarget
public import TetrominoDeposition.Mix.ShortfallTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TetrominoDeposition.Mix

open Graphical (Profile)
open Ages (Diagram)
open Gaussian (Walk)

/-! ### The dyadic argument, for functions only -/

/-- E of E:mix-16: the sum of the relative doubling errors from the age T on. -/
def dyadicError (c K δ T : ℝ) : ℝ := K / c * T ^ (-δ) / (1 - 2 ^ (-δ))

/-- l of E:mix-16, where a is a lower bound for the scale at the age T. -/
def cubeLow (c C K δ a T : ℝ) : ℝ := c / (2 * C) * Real.exp (-dyadicError c K δ T) * a ^ 3 / T

/-- u of E:mix-16, where b is an upper bound for the scale at the age T. -/
def cubeHigh (c C K δ b T : ℝ) : ℝ := 2 * C / c * Real.exp (dyadicError c K δ T) * b ^ 3 / T

/-- **L:mix-doubling**, the bounds l x ≤ A_x³ ≤ u x, with the constants of the book. T = 2^k is any
power of two with T^δ ≥ K/c from which on both bounds E:mix-15 hold. The scale A does not decrease
from T on, and lies between a > 0 and b at T. The constants are given numbers, so they are common to
all pairs R, A with the same data. -/
def DyadicCube : Prop :=
  ∀ (c C K δ a b : ℝ) (k : ℕ), 0 < c → 0 < C → 0 ≤ K → 0 < δ → 0 < a →
    let T : ℝ := 2 ^ k
    K / c * T ^ (-δ) ≤ 1 →
    ∀ (R : ℕ → ℝ) (A : ℝ → ℝ), MonotoneOn A (Ici T) → a ≤ A T → A T ≤ b →
      (∀ n : ℕ, T ≤ n → c * A n ^ 3 ≤ R n ∧ R n ≤ C * A n ^ 3 ∧
        |R (2 * n) - 2 * R n| ≤ K * (n:ℝ) ^ (-δ) * A n ^ 3) →
      ∀ x : ℝ, T ≤ x → cubeLow c C K δ a T * x ≤ A x ^ 3 ∧ A x ^ 3 ≤ cubeHigh c C K δ b T * x

/-! ### The response with one variance for each fraction -/

/-- **P:mix-c6**, and the response in P:mix-u-r. All constants precede the fraction. For each
fraction one variance D and one flat limit ν, chosen before the realization, the walk and the age,
serve every integer age n ≥ n₀: the comparison E:mix-35, two continuous derivatives near zero, both
bounds E:mix-15 and the covariance error E:mix-34 for every power m. -/
def UniformResponseOrder.{v} : Prop :=
  ∃ (lo hi : ℝ≥0) (γ e K c C K' δ : ℝ) (H : ℝ → ℝ) (n₀ : ℕ), 0 < lo ∧ lo ≤ hi ∧ 0 < γ ∧ 0 < e ∧
    0 < K ∧ 0 < c ∧ 0 < C ∧ 0 < K' ∧ 0 < δ ∧ (∀ m, 0 < H m) ∧ 1 ≤ n₀ ∧
    ∀ α : unitInterval, 0 < (α:ℝ) → ∃ (D : ℝ≥0) (ν : Measure (Profile ℝ)), lo ≤ D ∧ D ≤ hi ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S), X.α = α →
        X.FlatLimit ν ∧ ∀ (ξ : Gaussian.Law) [IsProbabilityMeasure ξ], Walk ξ D →
          MaximaClose X ν ξ γ e K n₀ ∧
          ∀ (n : ℕ) (A : ℝ), n₀ ≤ n → IsScale X n A →
            ContDiffAt ℝ 2 (leanMean X ξ n) 0 ∧
            c * A ^ 3 ≤ responseAt X ξ n ∧ responseAt X ξ n ≤ C * A ^ 3 ∧
            |responseAt X ξ (2 * n) - 2 * responseAt X ξ n| ≤ K' * (n:ℝ) ^ (-δ) * A ^ 3 ∧
            ∀ m : ℝ, 0 < m → ∀ r : ℕ, A ^ 2 ≤ r →
              |(D:ℝ) ^ 2 * responseAt X ξ n - squareCov X ξ n r| ≤
                H m * A ^ 3 * ((r:ℝ) / A ^ 2) ^ (-m)

/-! ### The conclusions, with common constants -/

/-- l s ≤ A_s³ ≤ u s at every real age s ≥ T, with one T for all fractions. -/
def UniformCube.{v} : Prop :=
  ∃ l u T : ℝ, 0 < l ∧ l ≤ u ∧ 1 ≤ T ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (s A : ℝ), T ≤ s → IsScale X s A →
      l * s ≤ A ^ 3 ∧ A ^ 3 ≤ u * s

/-- The small-slope form of L:mix-doubling: K(z) = g(z) - g(0) is quadratic on one interval of
slopes for all fractions, and so is the gain of the physical speed at the slope y with |d y| ≤ h. -/
def UniformQuadratic.{v} : Prop :=
  ∃ l u h : ℝ, 0 < l ∧ l ≤ u ∧ 0 < h ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S),
      (∀ z : ℝ, |z| ≤ h →
        l * z ^ 2 ≤ X.speed z - X.speed 0 ∧ X.speed z - X.speed 0 ≤ u * z ^ 2) ∧
      ∀ y : ℝ, |X.d * y| ≤ h →
        l * X.d ^ 3 * y ^ 2 ≤ X.physicalGap y ∧ X.physicalGap y ≤ u * X.d ^ 3 * y ^ 2

/-- E:mix-17 on the sticky clock, with the mean absolute deviation: both deviations of the flat
score are of the order s^(1/3) from one common age on. -/
def UniformFluctuation.{v} : Prop :=
  ∃ c C s₀ : ℝ, 0 < c ∧ c ≤ C ∧ 1 ≤ s₀ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (s : ℝ), s₀ ≤ s →
      MemLp (X.score 0 s 0 0) 2 X.law ∧ c * s ^ (1/3 : ℝ) ≤ X.fluct s 0 ∧
      X.fluct s 0 ≤ Real.sqrt (variance (X.score 0 s 0 0) X.law) ∧
      Real.sqrt (variance (X.score 0 s 0 0) X.law) ≤ C * s ^ (1/3 : ℝ)

/-! ### The supplies -/

/-- P:mix-c6 from G3 and G4. -/
def ResponseOrderSupply.{v} : Prop :=
  UniformMaxima.{v} → UniformResponse.{v} → UniformDoubling.{v} → UniformResponseOrder.{v}

/-- The cube from the response and E:mix-2. `DyadicCube` is a part of the unit, not an input. -/
def CubeSupply.{v} : Prop := UniformScale.{v} → UniformResponseOrder.{v} → UniformCube.{v}

/-- The slopes from the cube. -/
def QuadraticSupply.{v} : Prop := UniformScale.{v} → UniformCube.{v} → UniformQuadratic.{v}

/-- The fluctuation from the cube and E:mix-13 (B9). -/
def FluctuationSupply.{v} : Prop :=
  UniformScale.{v} → UniformDeviation.{v} → UniformCube.{v} → UniformFluctuation.{v}

/-- The unit G5. -/
def DyadicSupply.{v} : Prop :=
  DyadicCube ∧ ResponseOrderSupply.{v} ∧ CubeSupply.{v} ∧ QuadraticSupply.{v} ∧
    FluctuationSupply.{v}

end TetrominoDeposition.Mix
