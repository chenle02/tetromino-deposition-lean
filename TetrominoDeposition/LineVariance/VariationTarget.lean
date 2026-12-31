/-
Le Chen. B1 for T:line-variance (b). Variation under one common launch and comparison of two
fixed counts on the ring. L:slope-ages, Chapter 8, with the identity transform.
We adapt the comparison of growth with gaps between neighbouring columns in S. Chatterjee,
Existence of stationary ballistic deposition on the infinite lattice (2023).
-/
module

public import TetrominoDeposition.Ring.CellVariation
public import TetrominoDeposition.Ring.WordAverage

@[expose] public section
noncomputable section

set_option autoImplicit false
open MeasureTheory

namespace TetrominoDeposition.LineVariance

open Graphical TetrominoDeposition.Ring

/-- Mean absolute step across the bond (0,1) after n IID launches from flat. -/
def countSlope (L : ℕ) [NeZero L] (μ : Measure Mark) (n : ℕ) : ℝ :=
  avg L μ n (fun u => |run u 0 1 - run u 0 0|)

/-- E:variation for the identity, and the fixed-count form of E:slope-ages.
The older surface receives k launches before the j shared launches. -/
def CountVariation : Prop :=
  ∀ (L : ℕ) [NeZero L],
    (3 ≤ L → ∀ (a : Letter L), Landing.width a.2 < L → ∀ h k : Surface L,
      cyclicVar (launch h a - launch k a) ≤ cyclicVar (h - k)) ∧
    ∀ (μ : Measure Mark) [IsProbabilityMeasure μ], Admissible L μ →
      ∀ j k : ℕ, |countSlope L μ (j + k) - countSlope L μ j| ≤ countSlope L μ k

end TetrominoDeposition.LineVariance
