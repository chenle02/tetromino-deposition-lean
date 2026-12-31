/-
Le Chen. Comparison of two laws of three observations. Book, Chapter 16, in L:tt-double.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Moments.Covariance

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Endgame

namespace Three

abbrev Point := Fin 3 → ℝ

/-- The zero option is available for every threshold triple. -/
def offer (z x : Point) : ℝ :=
  max 0 (max (x 0 - z 0) (max (x 1 - z 1) (x 2 - z 2)))

/-- Indices may repeat. The empty product gives the constant one. -/
def monomial {k : ℕ} (i : Fin k → Fin 3) (x : Point) : ℝ :=
  ∏ j, x (i j)

def cov (P : Measure Point) : ℝ :=
  covariance (fun x : Point => x 0) (fun x : Point => (x 1 - x 2)^2) P

/-- The threshold time and the moment constant may depend on the order. -/
def Moments (P : ℕ → Measure Point) (ε : ℝ) : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∃ A : ℝ, 0 < A ∧ ∀ᶠ t : ℕ in atTop, ∀ i : Fin 3,
    Integrable (fun x : Point => |x i| ^ q) (P t) ∧
    (∫ x : Point, |x i| ^ q ∂P t) ≤ A * (t : ℝ) ^ ((q : ℝ) * (ε / 2))

end Three

/-- Conditional comparison for the normalized vectors of L:tt-double.
Only their laws occur. They can have atoms and need not be coupled. -/
def DoubleMoments : Prop :=
  ∀ (P Q : ℕ → Measure Three.Point) [∀ t, IsProbabilityMeasure (P t)]
    [∀ t, IsProbabilityMeasure (Q t)] (ε e : ℝ), 0 < ε → 5 * ε < e →
    Three.Moments P ε → Three.Moments Q ε →
    (∃ A : ℝ, 0 < A ∧ ∀ᶠ t : ℕ in atTop, ∀ z : Three.Point,
      |(∫ x, Three.offer z x ∂P t) - (∫ x, Three.offer z x ∂Q t)| ≤
        A * (t : ℝ) ^ (-e)) →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℕ in atTop,
      (∀ k : ℕ, k ≤ 3 → ∀ i : Fin k → Fin 3,
        Integrable (Three.monomial i) (P t) ∧ Integrable (Three.monomial i) (Q t) ∧
        |(∫ x, Three.monomial i x ∂P t) - (∫ x, Three.monomial i x ∂Q t)| ≤
          C * (t : ℝ) ^ (4 * ε - e)) ∧
      |Three.cov (P t) - Three.cov (Q t)| ≤ C * (t : ℝ) ^ (5 * ε - e)

end TetrominoDeposition.Endgame
