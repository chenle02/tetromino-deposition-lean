/- Le Chen. A4. A measurable reader for the candidate event on good clocks. -/
module

public import TetrominoDeposition.Sh.CutMass.Packed.Screen
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Packed

open Graphical Shells Anchor
open Shells.Variables (Scales)

open Shells.Diameter
open Anchor.Probe (Entry)
open Pairs (play)
open Shells.CuttingPlanarity (cutting)

variable {d : Data} {n : Counts} {v K H W R r : ℝ} {S : Scales} {z : Point}
  {a b c : Layer} {i j : ℤ} {A : Sources}

def passes (S : Scales) (d : Data) (v K r : ℝ) (z : Point) : Set Counts :=
  {n | ∃ i : Entry d.A, ∃ j : Entry d.right,
    Pairs.close d d.A (K*S.B r) i n ∧ Pairs.close d d.right (K*S.B r) j n ∧
    screen S d v K r z i.2 n ∧ screen S d v K r z j.2 n ∧
    Pairs.distinct d i.2 j.2 (fun _ => lo d z r) n}

lemma passes_meas (S : Scales) (d : Data) (v K r : ℝ) (z : Point) :
    MeasurableSet (passes S d v K r z) := by
  refine test_exists fun i => test_exists fun j => ?_
  exact (Pairs.close_meas d d.A (K*S.B r) i).inter
    ((Pairs.close_meas d d.right (K*S.B r) j).inter
      ((screen_meas S d v K r z i.2).inter ((screen_meas S d v K r z j.2).inter
        (Pairs.distinct_meas d i.2 j.2 (layer_const (lo d z r))))))

lemma passes_iff (hn : good n) (hr : 0 < r) (hz : Inside d r z) :
    n ∈ passes S d v K r z ↔ Candidate S d n v K r z := by
  constructor
  · rintro ⟨i,j,hi₀,hj,h₁,h₂,h₃⟩
    have hp := checked hn hi₀
    have hq := checked hn hj
    exact ⟨hz,_,_,(screen_iff hn.1 hr hz hp).mp h₁,(screen_iff hn.1 hr hz hq).mp h₂,
      (Pairs.distinct_iff hn hp.1 hq.1).mp h₃⟩
  · rintro ⟨_,p,q,hp,hq,hs⟩
    obtain ⟨i,hi₀,rfl⟩ := (Pairs.near_iff hn _).mp hp.1
    obtain ⟨j,hj,rfl⟩ := (Pairs.near_iff hn _).mp hq.1
    exact ⟨i,j,hi₀,hj,(screen_iff hn.1 hr hz hp.1).mpr hp,(screen_iff hn.1 hr hz hq.1).mpr hq,
      (Pairs.distinct_iff hn hp.1.1 hq.1.1).mpr hs⟩

def far (d : Data) (t : ℝ) (i j : Script) (n : Counts) :=
  Pairs.distinct d i j (fun _ => atLayer d t false) n

lemma far_meas (d : Data) (t : ℝ) (i j : Script) : MeasurableSet {n | far d t i j n} :=
  Pairs.distinct_meas d i j (layer_const _)

lemma far_iff {i j : Script} {t : ℝ} (hn : good n)
    (hp : path n (pre d.T) (post 0) (play d i n)) (hq : path n (pre d.T) (post 0) (play d j n)) :
    far d t i j n ↔ Separate d t (play d i n) (play d j n) :=
  (Pairs.distinct_iff (c := fun _ => atLayer d t false) hn hp hq).trans (apart_iff hp hq)

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Packed
