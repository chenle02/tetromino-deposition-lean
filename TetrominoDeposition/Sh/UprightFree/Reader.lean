/-
Le Chen. I11b. Read the bin endpoints and bar payments at two fixed physical times. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightFree.Events
public import TetrominoDeposition.Shells.Diameter.Read

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh.Upright.A2

open Graphical Shells Shells.Variables
open Diameter (Script readHistory readSet readHistory_valid readHistory_iff)

def script (l r : ℝ) (k : Script) (n : Counts) : History :=
  readHistory (before l) (after r) k (Anchor.axis n)

def passes (S : Scales) (s : ℝ) (z i j : ℤ) (l r : ℝ) (k : Script) : Set Counts :=
  {n | Anchor.axis n ∈ readSet (before l) (after r) k ∧
    (script l r k n).start ∈ Free.bin S s z i ∧
    (script l r k n).finish ∈ Free.bin S s z j}

lemma passes_meas (S : Scales) (s : ℝ) (z i j : ℤ) (l r : ℝ) (k : Script) :
    MeasurableSet (passes S s z i j l r k) := by
  let a := before l
  let b := after r
  have hi := (Set.to_countable (Free.bin S s z i)).measurableSet.preimage
    ((Diameter.read_start a b k).comp Anchor.axis_meas)
  have hj := (Set.to_countable (Free.bin S s z j)).measurableSet.preimage
    ((Diameter.read_finish a b k).comp Anchor.axis_meas)
  exact (Anchor.axis_meas (Diameter.readSet_meas a b k)).inter (hi.inter hj)

/-- Each script fixes tags and moves. The bar pays 4 or 3 for a
tagged step before division by 4. Its duration is fixed by the faces. -/
lemma script_centred_meas (v : ℝ) (l r : ℝ) (k : Script) :
    Measurable (fun n => centred v (script l r k n)) := by
  simp only [centred,cost,pay,History.duration,Bar.historyReward,script,
    readHistory,List.map_map,Function.comp_def,Diameter.readDecision,Bar.actionReward]
  exact measurable_const

lemma event_reader (S : Scales) (v s : ℝ) (z i j : ℤ) (l r b : ℝ) :
    ∃ E : Set Counts, MeasurableSet E ∧ ∀ n, regular n → (n ∈ E ↔ Hit S v s z i j l r b n) := by
  refine ⟨{n | ∃ k, n ∈ passes S s z i j l r k ∧ b < centred v (script l r k n)},
    test_exists fun k => (passes_meas S s z i j l r k).inter
      (measurableSet_lt measurable_const (script_centred_meas v l r k)),fun n hn => ?_⟩
  have hx := Anchor.axis_regular hn
  constructor
  · rintro ⟨k,⟨hk,hi,hj⟩,hv⟩
    exact ⟨script l r k n,readHistory_valid hx hk,hi,hj,hv⟩
  · rintro ⟨p,hp,hi,hj,hv⟩
    obtain ⟨k,hk,rfl⟩ := (readHistory_iff hx).mp hp
    exact ⟨k,⟨hk,hi,hj⟩,hv⟩

end TetrominoDeposition.Sh.Upright.A2
