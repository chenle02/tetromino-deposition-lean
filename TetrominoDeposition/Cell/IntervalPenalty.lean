/-
Le Chen. The displacement penalty on a deterministic interval of outputs. Book, Chapter 15,
first inequality (E:fixed-penalty).
-/
module

public import TetrominoDeposition.Cell.PassageTarget
public import TetrominoDeposition.Cell.FlatTarget

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω]

/-- All earlier cuts r ≤ t together, the physical output y in the interval of
radius B(t)² about z (diameter 2W), the physical input x free. A violation is
witnessed by one realized reward. -/
def intervalEvent (N : Ω → Counts) (M : Ω → Bits) (v : ℝ) (B : ℝ → ℝ) (t : Time)
    (z u : ℝ) : Set Ω :=
  {ω | ∃ r : Time, r ≤ t ∧ ∃ x y q : ℤ, |(y : ℝ) - z| ≤ B t ^ 2 ∧
    q ∈ weightsAt (N ω) (marks (M ω)) r t x y ∧
    u * B t < (q : ℝ) - ((t : ℝ) - r) * v + |(x : ℝ) - y| / (2 * B t)}

/-- E:fixed-penalty at every large horizon, uniform in the centre. -/
def IntervalPenalty (P : Measure Ω) (N : Ω → Counts) (M : Ω → Bits) (v : ℝ)
    (B : ℝ → ℝ) (t₀ C c : ℝ) : Prop :=
  ∀ t : Time, t₀ ≤ (t : ℝ) → ∀ z u : ℝ, 1 ≤ u →
    P.real (intervalEvent N M v B t z u) ≤ C * Real.exp (-(c*u))

end TetrominoDeposition.Cell
