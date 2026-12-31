/-
Le Chen. T:sh-order, I13 R1. L:sh-i13. Recenter the physical clocks at a quiet interior
cut. The cut forbids the one launch removed by the zero convention of the translated axis.
Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightPositiveCutsProofRange
public import TetrominoDeposition.Sh.UprightWindowsProofSplit
public import TetrominoDeposition.Exchange.PriceIdentity.BridgeMeas
public import TetrominoDeposition.Shells.PassageAgreement.Clock
public import TetrominoDeposition.Shells.AxisShift.Motion

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Classical NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.Refill.First

open Graphical (Time Counts Clocks good)
open Shells Cuts
open Shells.Variables (Scales radius)
open Exchange (Cut cuts bulk sixOptions)
open Anchor (pre post)
universe u v
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {S : Scales} {g : ℝ → ℝ} {d : Data} {m : Counts} {o : Cut}
  {C c K b ρ ζ ε γ L J : ℝ}

lemma admissible (hq : (d.atCut m o).Quiet) : Windows.Admissible (system d m o) := by
  refine ⟨hq.2.1,hq.1,rfl,hq.2.2.1,hq.2.2.2,?_⟩
  have hz : Cell.fieldOf 0 full = 0 := by
    funext p t
    change (if p.2 then (0 : ℕ) else 0) = 0
    simp
  have hr : RegularAxis (Cell.storeField 0, Cell.storeField (Cell.fieldOf m full)) := by
    refine ⟨0,m,full,full,Exchange.PriceIdentity.BelowMeas.good_zero_counts.1,hq.1.1,?_⟩
    rw [hz]
  have ha := (AxisShift.motion (o.1-d.H) o.2 (0, Cell.fieldOf m full) hr).2
  intro t i e _ _
  have ht : t - (system d m o).rest = t + (o.1 - d.H) := by
    change t - ((d.H : ℝ) - o.1) = _
    ring
  rw [ht]
  refine (ha t i e).trans (and_iff_right_of_imp ?_)
  intro hL ht
  subst t
  have he : 0 + (o.1 - d.H) = -((d.atCut m o).r : ℝ) := by
    change _ = -(↑((d.H : ℝ) - o.1).toNNReal : ℝ)
    rw [Real.coe_toNNReal ((d.H : ℝ) - o.1) (sub_nonneg.mpr hq.2.1.2.le)]
    ring
  rw [he] at hL
  exact hq.2.2.2 _ ((PassageAgreement.launch_iff (b := full) (u := 0)
    (i := i+o.2) (r := (d.atCut m o).r) hq.1.1 e).mp hL).1

end TetrominoDeposition.Sh.Upright.Refill.First
