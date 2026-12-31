/-
Le Chen. From the normalized triples to the doubling of curvature. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.DoubleMomentsTarget
public import TetrominoDeposition.Endgame.DyadicTarget

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped NNReal

namespace TetrominoDeposition.Endgame

namespace Doubling

/-- Only the integer restriction of the scale enters the covariance estimates. -/
def Scale (b : ℕ → ℝ) : Prop :=
  ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ n : ℕ in atTop, 1 ≤ b n ∧ b (2 * n) ≤ A * b n

/-- E:tt-gauss-cov. K m r is the covariance of the gain at age m with
the squared Gaussian increment between -r and r. D is the step variance. -/
def GaussCov (D : ℝ≥0) (R b : ℕ → ℝ) (K : ℕ → ℕ → ℝ) : Prop :=
  ∀ M : ℝ, 0 < M → ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
    ∀ r : ℕ, b m ^ 2 ≤ (r : ℝ) →
      |(D : ℝ) ^ 2 * R m - K m r| ≤
        C * b m ^ 3 * ((r : ℝ) / b m ^ 2) ^ (-M)

/-- Use this one radius at both ages. -/
def radius (b : ℕ → ℝ) (ε : ℝ) (n : ℕ) : ℕ :=
  ⌈(n : ℝ) ^ ε * b n ^ 2⌉₊

/-- Absolute errors in the original units. -/
def Negligible (f : ℕ → ℝ) : Prop :=
  ∀ M : ℝ, 0 < M → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    |f n| ≤ C * (n : ℝ) ^ (-M)

/-- Apply once to each of the two laws. U is the corresponding
unrestricted covariance. The gain contributes one scale factor,
and the square of the endpoint difference contributes two. -/
def Restriction (b : ℕ → ℝ) (P : ℕ → Measure Three.Point) (U : ℕ → ℝ) : Prop :=
  Negligible (fun n => U n - b n ^ 3 * Three.cov (P n))

/-- The fresh walk on the second interval gives the age-n covariance. -/
def Fresh (K : ℕ → ℕ → ℝ) (r : ℕ → ℕ) (V : ℕ → ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, V n = K n (r n)

/-- E:tt-far and linearity in the gain difference at the two ages. -/
def Far (K : ℕ → ℕ → ℝ) (r : ℕ → ℕ) (U : ℕ → ℝ) : Prop :=
  Negligible (fun n => U n - (K (2 * n) (r n) - K n (r n)))

/-- The complete conclusion of DoubleMoments, including the lower degrees. -/
def Compared (P Q : ℕ → Measure Three.Point) (ε e : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℕ in atTop,
    (∀ k : ℕ, k ≤ 3 → ∀ i : Fin k → Fin 3,
      Integrable (Three.monomial i) (P t) ∧ Integrable (Three.monomial i) (Q t) ∧
      |(∫ x, Three.monomial i x ∂P t) - (∫ x, Three.monomial i x ∂Q t)| ≤
        C * (t : ℝ) ^ (4 * ε - e)) ∧
    |Three.cov (P t) - Three.cov (Q t)| ≤ C * (t : ℝ) ^ (5 * ε - e)

end Doubling

/-- Conditional law-level wrapper for E:tt-double. P and Q are the laws
of the restricted normalized triples. U and V refer respectively to the
unrestricted middle and fresh covariances. The output is the additive
doubling input of DyadicOrder, before division by the curvature. -/
def DoubleCurvature : Prop :=
  ∀ (D : ℝ≥0) (ε e : ℝ), 0 < D → 0 < ε → 5 * ε < e →
    ∀ (R : ℕ → ℝ) (B : ℝ → ℝ) (K : ℕ → ℕ → ℝ),
    let b := fun n : ℕ => B (n : ℝ)
    let r := Doubling.radius b ε
    Doubling.Scale b → Doubling.GaussCov D R b K →
    ∀ (P Q : ℕ → Measure Three.Point) [∀ t, IsProbabilityMeasure (P t)]
      [∀ t, IsProbabilityMeasure (Q t)] (U V : ℕ → ℝ),
    Doubling.Compared P Q ε e →
    Doubling.Restriction b P U → Doubling.Restriction b Q V →
    Doubling.Fresh K r V → Doubling.Far K r U →
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      |R (2 * n) - 2 * R n| ≤ C * (n : ℝ) ^ (-δ) * B (n : ℝ) ^ 3

end TetrominoDeposition.Endgame
