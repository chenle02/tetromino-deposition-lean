/-
Le Chen. T:sh-order, I13e–g. D1. Stop the count record at the far end of the slab. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Slab.Depth
public import TetrominoDeposition.Cell.PhysicalModulusBridge
public import TetrominoDeposition.Shells.Lines.Records

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped Classical NNReal ENNReal

namespace TetrominoDeposition.Sh.Upright.Crossing

open Shells
open Cell (AxisZ Tag)
open Shells.Variables (Scales)
open Shells.Diameter (Region)
open Shells.Lines (Clock Datum Adds Agree Change Coupled Allowed)

open Graphical Cell.PhysicalModulus

namespace Slab

def stop (T : Time) (n : Counts) := (stopped n (fun _ => (1,true)) T).1

lemma stop_meas (T : Time) : Measurable (stop T) :=
  Measurable.of_eval fun i => Measurable.of_eval fun t =>
    ((show Measurable (id : Counts → Counts) from measurable_id).eval (a := i)).eval (a := min t T)

lemma stop_regular {n : Counts} (h : regular n) (T : Time) : regular (stop T n) :=
  regular_stopped h _ _

lemma stop_good {n : Counts} (h : good n) (T : Time) : good (stop T n) :=
  good_stopped h _ _

lemma stop_ring {T t : Time} {n : Counts} (i : ℤ) (ht : t ≤ T) :
    ring (stop T n) i t ↔ ring n i t := stopped_ring_iff _ _ _ _ _ ht

lemma stop_eq {T : Time} {n m : Counts} (hn : regular n) (hm : regular m)
    (hr : ∀ i t, t ≤ T → (ring n i t ↔ ring m i t)) : stop T n = stop T m := by
  apply Lines.counts_ext (stop_regular hn T) (stop_regular hm T)
  intro i t
  by_cases ht : t ≤ T
  · rw [stop_ring i ht,stop_ring i ht,hr i t ht]
  · exact iff_of_false (fun h => ht (stopped_ring_le _ _ _ _ _ h))
      (fun h => ht (stopped_ring_le _ _ _ _ _ h))

end Slab

end TetrominoDeposition.Sh.Upright.Crossing
