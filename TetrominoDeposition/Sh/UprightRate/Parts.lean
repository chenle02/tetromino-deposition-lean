/- Le Chen. I5, the gain rate and the fast return, Chapter 20. Adapted from SQ1 Q6,
Sh/Tests/PartsTarget.lean. Internal statements. -/
module

public import TetrominoDeposition.Sh.UprightContacts.LocalTests

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Topology

namespace TetrominoDeposition.Sh.Upright.Gain

open Graphical BarTest

universe u

/-- The gain rate with its quadratic lower bound. -/
def RateFacts (I : ℝ → ℝ) : Prop :=
  (∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N → ∀ b : ℝ, 0 < b →
      (∀ m : ℕ, 1 ≤ m → 0 < gainProb P N b m) ∧
      IsGLB ((fun m : ℕ => BarTest.cost P N b m) '' {m | 1 ≤ m}) (I b) ∧
      Tendsto (fun m : ℕ => BarTest.cost P N b m) atTop (𝓝 (I b))) ∧
  I 0 = 0 ∧ MonotoneOn I (Ici 0) ∧ ConvexOn ℝ (Ici 0) I ∧
  ∃ c : ℝ, 0 < c ∧ ∀ b : ℝ, 0 < b → b ≤ 1 → c * b^2 ≤ I b

end TetrominoDeposition.Sh.Upright.Gain
