/-
Le Chen. Proof of L:mix-cost: the statements of the parts that are proved
apart from each other. One window holds the ages [s, s + 4 H], durations between H and 2 H and
paths with one end near z. The steep paths, the upper bound for paths with few subdivisions
and the lower bound for all paths are three statements about one such window. Book, Chapter
19.
-/
module

public import TetrominoDeposition.Mix.CostTarget

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.Costs

open Ages (Diagram)
open Shells.Dual (phi)

/-- The ages r ≤ f lie in [s, s + 4 H], at a distance between H and 2 H, and one of the two sites is
within R of z. -/
def InWindow (s H R z r f : ℝ) (x y : ℤ) : Prop :=
  s ≤ r ∧ f ≤ s + 4 * H ∧ H ≤ f - r ∧ f - r ≤ 2 * H ∧ (|(x:ℝ) - z| ≤ R ∨ |(y:ℝ) - z| ≤ R)

/-- Paths that are steeper than the speed qs of the age rs cost at least the linear continuation of
the dual cost, up to the factor 1 - ε. The exponent p does not depend on rs. -/
def SteepBound.{v} : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 4 → ∃ (p : ℕ) (r₀ : ℝ), 1 ≤ r₀ ∧ ∀ rs : ℝ, r₀ ≤ rs →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (A lam : ℝ),
      IsScale X rs A →
        let qs := A ^ 2 / rs
        lam * qs - (X.speed lam - X.speed 0) = phi X.speed qs →
          ∀ s H z w : ℝ, 1 ≤ w → C * w ^ p ≤ H → H ≤ s →
            X.law.real {ω | ¬ ∀ (r f : ℝ) (x y : ℤ), InWindow s H (H * qs) z r f x y →
              qs * (f - r) ≤ |(x:ℝ) - y| → CostsAtLeast X r f x y
                ((1 - ε) * ((f - r) * (lam * |((x:ℝ) - y) / (f - r)| -
                  (X.speed lam - X.speed 0)))) ω} ≤ C * Real.exp (-w)

/-- Two sites at most w^m B² apart, where B is the scale of H, are joined at a cost of at most
C w^p B. -/
def FewUpper.{v} : Prop :=
  ∀ m : ℕ, ∃ (p : ℕ) (C : ℝ), 1 ≤ C ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (s H B z w : ℝ), 1 ≤ w → C * w ^ p ≤ H →
      IsScale X H B → H ≤ s →
        X.law.real {ω | ¬ ∀ (r f : ℝ) (x y : ℤ), InWindow s H (w ^ m * B ^ 2) z r f x y →
          |(x:ℝ) - y| ≤ w ^ m * B ^ 2 → Connects X r f x y (C * w ^ p * B) ω} ≤ C * Real.exp (-w)

/-- All paths of one window cost at least -C w^p B. -/
def FewLower.{v} : Prop :=
  ∃ (p : ℕ) (C : ℝ), 1 ≤ C ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (s H B z w : ℝ), 1 ≤ w → C * w ^ p ≤ H →
      IsScale X H B → H ≤ s →
        X.law.real {ω | ¬ ∀ (r f : ℝ) (x y : ℤ), InWindow s H (B ^ 2) z r f x y →
          CostsAtLeast X r f x y (-(C * w ^ p * B)) ω} ≤ C * Real.exp (-w)

end TetrominoDeposition.Mix.Costs
