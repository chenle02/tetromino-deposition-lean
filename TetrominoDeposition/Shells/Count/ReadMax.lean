/-
Le Chen. Attainment and slack with random face values. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.ReadPrice

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ Tag)
open Diameter (Script readHistory readSet readSet_meas readHistory_iff readHistory_valid)
open Graphical (test_exists test_forall test_const test_imp)

open Diameter (maximum_iff)

variable {Y : Type*} [MeasurableSpace Y] {b : AxisZ × Y → Rewards}

def onTop (N : ℝ) (b : AxisZ × Y → Rewards) (j : Bool) (i : Script) : Set (AxisZ × Y) :=
  {w | w ∈ eligible N b j i ∧
    ∀ k, w ∈ eligible N b j k → pathScore N b j k w ≤ pathScore N b j i w}

def closeScore (N a : ℝ) (b : AxisZ × Y → Rewards) (j : Bool) (i : Script) :
    Set (AxisZ × Y) :=
  {w | w ∈ eligible N b j i ∧
    ∃ k, w ∈ onTop N b j k ∧ pathScore N b j k w - pathScore N b j i w ≤ a}

lemma onTop_meas (hb : MeasurableRewards b) (N : ℝ) (j : Bool) (i : Script) :
    MeasurableSet (onTop N b j i) :=
  (eligible_meas hb N j i).inter (test_forall fun k => test_imp (eligible_meas hb N j k)
    (measurableSet_le (pathScore_meas hb N j k) (pathScore_meas hb N j i)))

lemma closeScore_meas (hb : MeasurableRewards b) (N a : ℝ) (j : Bool) (i : Script) :
    MeasurableSet (closeScore N a b j i) :=
  (eligible_meas hb N j i).inter (test_exists fun k => (onTop_meas hb N j k).inter
    (measurableSet_le ((pathScore_meas hb N j k).sub (pathScore_meas hb N j i)) measurable_const))

variable {N a s : ℝ} {j : Bool} {w : AxisZ × Y} {i : Script} {p : History}

omit [MeasurableSpace Y] in
lemma top_maximum (hx : RegularAxis w.1) (h : w ∈ onTop N b j i) :
    Maximum (whole N w.1) (price (b w) j) ↑(pathScore N b j i w) := by
  refine maximum_iff.mpr ⟨⟨_,eligible_score hx h.1⟩,?_⟩
  intro q u hq
  obtain ⟨k,hk,_,rfl⟩ := score_script (b := b) hx hq
  exact h.2 k hk

omit [MeasurableSpace Y] in
lemma maximum_script (hx : RegularAxis w.1)
    (h : Maximum (whole N w.1) (price (b w) j) ↑s) :
    ∃ i, w ∈ onTop N b j i ∧ pathScore N b j i w = s := by
  obtain ⟨⟨q,hq⟩,hu⟩ := maximum_iff.mp h
  obtain ⟨i,hi,_,rfl⟩ := score_script (b := b) hx hq
  exact ⟨i,⟨hi,fun _ hk => hu _ _ (eligible_score hx hk)⟩,rfl⟩

omit [MeasurableSpace Y] in
lemma closeScore_contender (hx : RegularAxis w.1) (h : w ∈ closeScore N a b j i) :
    Contender (whole N w.1) (price (b w) j) a (fullPath N i w.1) := by
  obtain ⟨hi,k,hk,hle⟩ := h
  exact ⟨_,⟨_,_,top_maximum hx hk,eligible_score hx hi,rfl⟩,hle⟩

omit [MeasurableSpace Y] in
lemma contender_script (hx : RegularAxis w.1)
    (h : Contender (whole N w.1) (price (b w) j) a p) :
    ∃ i, w ∈ closeScore N a b j i ∧ fullPath N i w.1 = p := by
  obtain ⟨_,⟨_,_,hm,hp,rfl⟩,hd⟩ := h
  obtain ⟨k,hk,rfl⟩ := maximum_script (b := b) hx hm
  obtain ⟨i,hi,he,rfl⟩ := score_script (b := b) hx hp
  exact ⟨i,⟨hi,k,hk,hd⟩,he⟩

lemma reads_reached (hb : MeasurableRewards b) (N : ℝ) :
    ∃ A : Set (AxisZ × Y), MeasurableSet A ∧
      ∀ w, RegularAxis w.1 → (w ∈ A ↔ Reached N w.1 (b w)) := by
  refine ⟨{w | ∀ j, ∃ i, w ∈ onTop N b j i},
    test_forall fun j => test_exists (onTop_meas hb N j),fun w hx => ?_⟩
  constructor
  · intro h j
    obtain ⟨i,hi⟩ := h j
    exact ⟨_,top_maximum hx hi⟩
  · intro h j
    obtain ⟨s,hs⟩ := h j
    obtain ⟨i,hi,_⟩ := maximum_script (b := b) hx hs
    exact ⟨i,hi⟩

end TetrominoDeposition.Shells.Count
