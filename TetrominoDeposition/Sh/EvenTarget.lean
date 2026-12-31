/-
Le Chen. T:sh-order. Physical speed under reflection for the two Dirac laws. Book,
L:tilt-dependence (Chapter 4), P:sh-equilibrium and L:sh-i3 (Chapter 20). Statement only.
-/
module

public import TetrominoDeposition.Cell.VelocityTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory

namespace TetrominoDeposition.Sh
open Graphical

universe u

/-- Reflection reverses the tilt at the fixed physical output zero.
The two speeds are evaluated on the same marked clocks. -/
def DiracSpeedEven (g : Mark) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts) (B : Ω → Marks), Inputs (Measure.dirac g) P N B →
    ∀ x : ℝ, Cell.velocity P N B (-x) = Cell.velocity P N B x

/-- The supported square (shape 10) and the edge-first upright bar (shape 1) of T:sh-order, with
physical heights and rate-one clocks. -/
def EvenSpeed : Prop :=
  DiracSpeedEven.{u} (10, false) ∧ DiracSpeedEven.{u} (1, true)

end TetrominoDeposition.Sh
