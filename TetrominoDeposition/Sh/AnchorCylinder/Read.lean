/- Le Chen. Square V.3. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.AnchorCylinder.Windows

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.AnchorCylinder
open Graphical Shells Anchor Exchange Cuts Refill AnchorTestCount
open Shells.Variables (Scales)
universe u

open Shells.Diameter
open scoped Topology

namespace Observe
variable {Q : Box} {n : Counts} {p q : History} {w : ℝ}

open Anchor.Probe

def input (d : Data) (n : Counts) : Input := (n,(d.T,false),(0,true),(0,true))

lemma input_meas (d : Data) : Measurable (input d) :=
  measurable_id.prodMk measurable_const

def runAt (d : Data) (i : Script) (n : Counts) := hist (input d n) i

lemma observe_site (d : Data) (i : Script) (a : ℝ) (j : Diameter.Probe) :
    Measurable (fun n => (runAt d i n).site (look n a j)) :=
  (read_site (pre d.T) (post 0) i (probe_read (before a) (post 0) j)).comp axis_meas

lemma observe_age (d : Data) (a : ℝ) (j : Diameter.Probe) :
    Measurable (fun n => age d (look n a j)) :=
  ((probe_read (before a) (post 0) j).1.comp axis_meas).add measurable_const

lemma trace_meas (d : Data) (t R : ℝ) (i j : Script) (G : ℤ → ℤ → Prop) :
    MeasurableSet {n | Trace d n t R (runAt d i n) (runAt d j n) G} := by
  apply test_forall
  intro l
  let a := t-R-d.T
  refine test_imp (measurableSet_le (continuous_abs.measurable.comp ((observe_age d a l).sub (measurable_const (a := t))))
    measurable_const) ?_
  exact ((observe_site d i a l).prodMk (observe_site d j a l))
    (Set.to_countable {z : ℤ × ℤ | G z.1 z.2}).measurableSet

lemma meet_meas (d : Data) (i j : Script) (a b : ℝ) :
    MeasurableSet {n | Meet d n (runAt d i n) (runAt d j n) a b} := by
  refine test_exists fun r => test_exists fun l => ?_
  have h := probe_read (before r) (post 0) l
  exact (observe_age d r l measurableSet_Ioo).inter
    ((axis_meas ((layer_const (pre d.T)).le h)).inter
      ((axis_meas (h.le (layer_const (post 0)))).inter
        (measurableSet_eq_fun (observe_site d i r l) (observe_site d j r l))))

lemma check_meas (Q : Box) (w : ℝ) (i j : Script) :
    MeasurableSet {n | Check Q n w (runAt Q.d i n) (runAt Q.d j n)} := by
  unfold Check
  rw [ofPred_and]
  exact (trace_meas _ _ _ i j _).inter (test_exists fun l => test_forall fun r =>
    test_imp (test_const _) (test_imp (test_const _) (meet_meas _ i j _ _)))

abbrev Ticket (Q : Box) (J : Bool) := Entry (listOf Q.d J)

def Fits (Q : Box) (n : Counts) (i : Script) (L : ℝ) : Prop :=
  Trace Q.d n Q.b.1 (6*Q.r) (runAt Q.d i n) (runAt Q.d i n)
    (fun x _ => |(x:ℝ)-Q.b.2| ≤ L)

def Possible (Q : Box) (J : Bool) (n : Counts) (i : Ticket Q J) : Prop :=
  allowed (listOf Q.d J) (input Q.d n) i ∧ Fits Q n i.2 (Q.D*Q.W)

def Keep (Q : Box) (J : Bool) (n : Counts) (h : ℝ) (i : Ticket Q J) : Prop :=
  Possible Q J n i ∧ (∀ j, Possible Q J n j →
    value (listOf Q.d J) j - value (listOf Q.d J) i ≤ h) ∧
  Fits Q n i.2 ((Q.D-1)*Q.W)

def event (Q : Box) (σ w : ℝ) : Set Counts :=
  {n | ∃ J, ∃ i j : Ticket Q J, Keep Q J n (σ*Q.B) i ∧ Keep Q J n (σ*Q.B) j ∧
    ¬ Check Q n w (runAt Q.d i.2 n) (runAt Q.d j.2 n)}

lemma event_meas (Q : Box) (σ w : ℝ) : MeasurableSet (event Q σ w) := by
  have hf (i : Script) (L : ℝ) : MeasurableSet {n | Fits Q n i L} :=
    trace_meas _ _ _ i i (fun x _ => |(x:ℝ)-Q.b.2| ≤ L)
  have hp (J : Bool) (i : Ticket Q J) : MeasurableSet {n | Possible Q J n i} :=
    (((input_meas Q.d) (valid_meas i.2)).inter
      (test_const (i.2.1 = (listOf Q.d J).site i.1))).inter (hf i.2 _)
  have hk (J : Bool) (i : Ticket Q J) : MeasurableSet {n | Keep Q J n (σ*Q.B) i} :=
    (hp J i).inter ((test_forall fun j => test_imp (hp J j)
      (test_const (value (listOf Q.d J) j - value (listOf Q.d J) i ≤ σ*Q.B))).inter (hf i.2 _))
  exact test_exists fun J => test_exists fun i => test_exists fun j =>
    (hk J i).inter ((hk J j).inter (check_meas Q w i.2 j.2).compl)

end Observe
end TetrominoDeposition.Sh.AnchorCylinder
