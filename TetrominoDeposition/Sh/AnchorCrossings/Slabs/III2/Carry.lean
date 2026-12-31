/- Le Chen. D1, III.2. Book, Chapter 20. Adapted from Sh/UprightSlabCostsProofCarry.lean for
square anchor pay. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III2.Weighted
public import TetrominoDeposition.Shells.HistoryJoin.Slide
public import TetrominoDeposition.Shells.Intervals.Extend

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Crossing.Slab.III2.Plane

open Graphical (Counts Time good regular ring Clocks)
open Shells Shells.Variables
open Cell (AxisZ)

open PanelShift
open HistoryJoin (slide_layer slide_required)

variable {X Y : AxisZ} {l m r v K : ℝ} {a b : Layer} {x y : ℤ}

lemma carry_cost (r v : ℝ) (p : History) : cost v (carry r p) = cost v p := by
  rw [cost,cost,carry_duration]
  simp [pay,carry]

lemma carry_finish (r : ℝ) (p : History) : (carry r p).finish = p.finish :=
  carry_site r p p.last

lemma carry_displacement (r : ℝ) (p : History) :
    (carry r p).displacement = p.displacement := by
  rw [History.displacement, History.displacement, carry_finish]
  rfl

def Aligned (n : Counts) (X : AxisZ) (r : ℝ) : Prop :=
  ∀ t : ℝ, t < 0 → ∀ z, Launch (Anchor.axis n) t z ↔ Launch X (t+r) z

variable {n : Counts}

end TetrominoDeposition.Sh.Crossing.Slab.III2.Plane
