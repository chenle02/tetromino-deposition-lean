/-
Le Chen. T:sh-order, I13e–g. D1. Countable tests for finite search depth. Book, Chapter
20. Uses Graphical.series_iff_grids and adapts Graphical.measurable_ordered.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Comparison
public import TetrominoDeposition.Graphical.Depth
public import TetrominoDeposition.Graphical.Selection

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

open Graphical

namespace Slab

private theorem grid_meas (s r : Time) (J C : Finset ℤ) (k : ℕ) (x : ℤ) (m : ℕ) :
    MeasurableSet (ordered (id : Counts → Counts) s r J C k x m) := by
  induction k generalizing x m with
  | zero => simp [ordered]
  | succ k ih =>
    rw [ordered]
    have hm (p : ℤ × ℕ) : MeasurableSet (occupied (id : Counts → Counts) s r p) := by
      have h : Measurable (id : Counts → Counts) := measurable_id
      have hb : Measurable (binCount (id : Counts → Counts) s r p) :=
        h.eval.eval.sub h.eval.eval
      exact hb (to_countable _).measurableSet
    exact MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
      MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
        MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => (hm _).inter (ih _ _)

def depthTest : Set Counts :=
  {n | ∀ x : ℤ, ∀ H : ℕ, ∃ k : ℕ, ¬ ∀ᶠ m in atTop,
    n ∈ ordered id 0 (mesh 0 H m) (Finset.Icc 0 3) (Finset.Icc (-1) 4) (k+1) x m}

lemma depth_meas : MeasurableSet depthTest := by
  unfold depthTest
  simp only [eventually_atTop]
  refine test_forall fun x => test_forall fun H => test_exists fun k => ?_
  have hm : MeasurableSet {n : Counts | ∃ j : ℕ, ∀ m ≥ j,
      n ∈ ordered id 0 (mesh 0 H m) (Finset.Icc 0 3) (Finset.Icc (-1) 4) (k+1) x m} :=
    test_exists fun j => test_forall fun m =>
      test_imp (test_const (j ≤ m)) (grid_meas _ _ _ _ _ _ _)
  exact hm.compl

lemma depth_iff {n : Counts} (hn : regular n) : n ∈ depthTest ↔ good n := by
  have eq (k : ℕ) (x : ℤ) (H : ℕ) :
      chain n 0 k x (Ioc 0 H) ↔ ∀ᶠ m in atTop,
        n ∈ ordered id 0 (mesh 0 H m) (Finset.Icc 0 3) (Finset.Icc (-1) 4) k x m :=
    (chain_series n 0 k x _).trans (series_iff_grids (N := id) (ω := n) hn bot_le)
  constructor
  · intro h
    refine ⟨hn,fun s t _ x => ?_⟩
    obtain ⟨H,hH⟩ := exists_nat_ge t
    obtain ⟨k,hk⟩ := h x H
    refine ⟨k,fun he => hk ((eq _ _ _).mp ?_)⟩
    rw [chain_series] at he ⊢
    exact series_widen he bot_le (fun _ hu => ⟨lt_of_le_of_lt bot_le hu.1,hu.2.trans hH⟩)
  · intro h x H
    obtain ⟨k,hk⟩ := h.2 0 H bot_le x
    exact ⟨k,fun he => hk ((eq _ _ _).mpr he)⟩

end Slab

end TetrominoDeposition.Sh.Upright.Crossing
