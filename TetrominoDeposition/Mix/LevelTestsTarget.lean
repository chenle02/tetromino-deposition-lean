/- Le Chen. The interface between the tests of the levels and the sum
over the cut. A helper statement, not a target of the book. -/
module

public import TetrominoDeposition.Mix.BoxRedrawPair

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Mix

open Graphical (Time)
open Ages (Diagram)
open Cell (ClockField clocksOf)
open Cell.SpatialTest Cell.BoxRedraw Cell.Competition

/-- The radius and duration of the box of the level J above the scale L. -/
def levelRad (L J : ℕ) : Time := 2 ^ (L + 9 * J)

/-- Tests at all levels above a given local test F₀ of the radius 2^L at the site i, in boxes that
end at the age b. The age b may be zero. If no test above the level J fails, then the old best
rewards at b are flat near i, a redraw of the box J is bad with probability at most one half, and
a redraw that is not bad gives a `BoxPair`. The constants depend on om alone. -/
def LevelTests.{v} : Prop :=
  ∀ om : ℝ, 0 < om → om < 1 → ∃ C c Dl : ℝ, 1 ≤ C ∧ 0 < c ∧ 1 ≤ Dl ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (i : ℤ) (b : Time) (L : ℕ),
      let R : ℕ → Time := levelRad L
      let Z : ℕ → Set ℤ := fun J => slabSites i (R J)
      ∀ F₀ : Set ClockField, IsLocal (strip (Z 0) (X.physical (b - R 0 : Time)) (X.physical b)) F₀ →
      ∃ Φ D : ℕ → Set ClockField, Φ 0 = F₀ ∧
        (∀ J, IsLocal (strip (Z J) (X.physical (b - R J : Time)) (X.physical b)) (Φ J)) ∧
        (∀ J, MeasurableSet (D J)) ∧
        (∀ J, X.law {ω | clocksOf X.N X.B ω ∈ Φ (J+1)} ≤ ENNReal.ofReal
          (C * Real.exp (-(c * (2:ℝ) ^ (((L + 9 * (J+1) : ℕ) : ℝ) * (1 - om)))))) ∧
        (∀ J, ∀ᵐ ω ∂X.law, (∀ J', J < J' → clocksOf X.N X.B ω ∉ Φ J') →
          redrawChance X.law X.N X.B (Z J) (X.physical (b - R J : Time)) (X.physical b) (D J)
            (clocksOf X.N X.B ω) ≤ 1/2) ∧
        ∀ J, ∀ᵐ w ∂(X.law.prod X.law),
          let x := clocksOf X.N X.B w.1
          let x' := boxRedraw X (Z J) (b - R J) b x (clocksOf X.N X.B w.2)
          (∀ J', J < J' → x ∉ Φ J') →
            (∀ y z : ℤ, |(y:ℝ) - i| ≤ R J → |(z:ℝ) - i| ≤ R J →
              |layerBest X.d (fieldE X x) (fieldS X x) true b y -
                layerBest X.d (fieldE X x) (fieldS X x) true b z| ≤ Dl * R J) ∧
            (x' ∉ D J → ∃ (A : Time) (K G : ℝ), 0 ≤ G ∧ 2 * (2*K + G) ≤ Dl * R J ∧
              BoxPair X.d (fieldE X x) (fieldE X x') (fieldS X x) (fieldS X x') A (b - R J) b i
                (R J) K G)

/-- The tests of the levels. -/
def LevelTestsSupply.{v} : Prop := UniformRange.{v} → LevelTests.{v}

end TetrominoDeposition.Mix
