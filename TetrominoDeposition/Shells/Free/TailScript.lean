/-
Le Chen. Read bin endpoints and confined paths at deterministic faces. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Free.Objects
public import TetrominoDeposition.Shells.Interior.CylRead
public import TetrominoDeposition.Shells.Interior.CertBox

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Free

open MeasureTheory
open scoped ENNReal

open Cell (AxisZ)
open Variables (Scales)
open Diameter (Script Probe readSet readSet_meas read_start read_finish read_site
  read_reward probe_read)
open Interior (scriptBand Probed)
open Graphical (test_const test_forall test_imp)

namespace Tail

def passes (S : Scales) (s : ℝ) (z i j : ℤ) (J : Set ℤ) (l u : ℝ) (k : Script) :
    Set AxisZ :=
  {X | l < u ∧ X ∈ readSet (before l) (after u) k ∧
    (scriptBand l u k X).start ∈ bin S s z i ∧ (scriptBand l u k X).finish ∈ bin S s z j ∧
    Probed (before l) (after u) J X (scriptBand l u k X)}

lemma passes_meas (S : Scales) (s : ℝ) (z i j : ℤ) (J : Set ℤ) (l u : ℝ) (k : Script) :
    MeasurableSet (passes S s z i j J l u k) := by
  let a := before l
  let b := after u
  have hi := (Set.to_countable (bin S s z i)).measurableSet.preimage (read_start a b k)
  have hj := (Set.to_countable (bin S s z j)).measurableSet.preimage (read_finish a b k)
  have hp : MeasurableSet {X | Probed a b J X (scriptBand l u k X)} := by
    unfold Probed
    refine test_forall fun r => ?_
    have hc := probe_read a b r
    exact test_imp (hc.inside a b)
      ((Set.to_countable J).measurableSet.preimage (read_site a b k hc))
  exact (test_const (l < u)).inter ((readSet_meas a b k).inter (hi.inter (hj.inter hp)))

lemma script_weight (S : Scales) (v rate s l u : ℝ) (k : Script) :
    Measurable (fun X => weight S v rate s (scriptBand l u k X)) := by
  have hr := (measurable_of_countable (fun n : ℤ => (n:ℝ))).comp
    (read_reward (before l) (after u) k)
  have hm : Measurable (fun X => (scriptBand l u k X).centered v) :=
    hr.sub (measurable_const (a := v * (u-l)))
  exact ((measurable_const (a := rate)).mul (hm.div_const (S.B s))).exp.ennreal_ofReal

end Tail

end TetrominoDeposition.Shells.Free
