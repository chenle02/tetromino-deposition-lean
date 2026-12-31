/-
Le Chen. S6 insertion. Countably many crossing tests for simultaneous jumps. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Insertion.SplitSide
public import TetrominoDeposition.Graphical.Selection

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ Tag)
open Graphical (Time)

open Cell (RecordZ)
open Split (side)
open Graphical (test_forall test_const test_imp)

def meshProbe (x : RecordZ) (z : Tag) (i : ℤ) (q : ℚ) : Prop :=
  i < x z (q:ℝ).toNNReal

/-- If two crossed levels agree on every rational time, the two labels coincide. -/
def MeshSimple (x : RecordZ) : Prop :=
  ∀ (z w : Tag) (i j : ℤ) (q : ℚ), x z 0 ≤ i → x w 0 ≤ j → meshProbe x z i q →
    (∀ r : ℚ, meshProbe x z i r ↔ meshProbe x w j r) → z = w ∧ i = j

def SimpleCounts (Y : AxisZ) : Prop := ∀ e : Bool, MeshSimple (side Y e)

lemma mesh_probe_meas (z : Tag) (i : ℤ) (q : ℚ) :
    MeasurableSet {x | meshProbe x z i q} :=
  measurableSet_lt measurable_const ((measurable_pi_apply z).eval (a := (q:ℝ).toNNReal))

lemma mesh_simple_meas : MeasurableSet {x | MeshSimple x} := by
  unfold MeshSimple
  refine test_forall fun z => test_forall fun w => test_forall fun i => test_forall fun j =>
    test_forall fun q => test_imp ?_ (test_imp ?_ (test_imp (mesh_probe_meas z i q)
      (test_imp (test_forall fun r => ?_) (test_const _))))
  · exact measurableSet_le ((measurable_pi_apply z).eval (a := 0)) measurable_const
  · exact measurableSet_le ((measurable_pi_apply w).eval (a := 0)) measurable_const
  · simp only [iff_iff_implies_and_implies]
    have h := mesh_probe_meas z i r
    have k := mesh_probe_meas w j r
    exact (test_imp h k).inter (test_imp k h)

lemma simple_meas : MeasurableSet {Y | SimpleCounts Y} := by
  unfold SimpleCounts
  refine test_forall fun e => mesh_simple_meas.preimage (f := fun Y => side Y e) ?_
  cases e
  · exact measurable_snd
  · exact measurable_fst

end TetrominoDeposition.Shells.Insertion
