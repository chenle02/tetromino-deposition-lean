/-
Le Chen. T:sh-order, I10b. P:sh-bar-count II. Book, Chapter 20. Tilted maxima in the
physical normalization. Adapted from Cell.PhysicalExcess modules Base and
PhysicalExcessTarget.
-/
module

public import TetrominoDeposition.Sh.UprightRatiosProofData

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Upright.Ratios

open Graphical
open Shells Shells.Variables
open Cell (Bits)

namespace Excess

open Cell Endgame Function Cell.PhysicalExcess Cell.PhysicalScaleRatio Gaussian
open scoped ENNReal

def excessSet {Ω : Type*} (N : Ω → Counts)
    (v₀ b : ℝ) (w l : Time) (z L D e : ℝ) : Set Ω :=
  {ω | ∃ x y q : ℤ, q ∈ weightsAt (N ω) Upright.M w (w + l) x y ∧
    |(y : ℝ) - z| ≤ D * b ^ 2 ∧
    -L ≤ ((q : ℝ) - (l : ℝ) * v₀) / b ∧
    1 + e < ((x : ℝ) - (y : ℝ)) / b ^ 2}

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The book's A at p = h b and width b². -/
def tilted (N : Ω → Counts) (v₀ h b : ℝ) (t : Time) (y : ℤ) (ω : Ω) : ℝ :=
  (scoreFromZero N (fun _ => Upright.M) .output h y t ω - (t : ℝ) * v₀) / (h * b ^ 2)

/-- The normalization for concatenation at one slope h with k = κ(h). -/
def scaled (N : Ω → Counts) (v₀ h k : ℝ) (t : Time) (y : ℤ) (ω : Ω) : ℝ :=
  (scoreFromZero N (fun _ => Upright.M) .output h y t ω - (t : ℝ) * v₀) / ((t : ℝ) * k)

variable {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

lemma tilted_int (hm : Clocks P N) (v₀ h b : ℝ) (t : Time) (y : ℤ) :
    Integrable (tilted N v₀ h b t y) P :=
  ((fromZero_int (bar_inputs hm) .output h y t).sub
    (integrable_const ((t : ℝ) * v₀))).div_const _

lemma scaled_int (hm : Clocks P N) (v₀ h k : ℝ) (t : Time) (y : ℤ) :
    Integrable (scaled N v₀ h k t y) P :=
  ((fromZero_int (bar_inputs hm) .output h y t).sub
    (integrable_const ((t : ℝ) * v₀))).div_const _

end Excess

end TetrominoDeposition.Sh.Upright.Ratios
