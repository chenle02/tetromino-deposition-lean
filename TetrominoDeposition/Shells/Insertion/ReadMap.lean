/-
Le Chen. S6 insertion. Recover a sorted code from increments on rational subintervals. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Insertion.ReadDecode
public import TetrominoDeposition.Shells.Insertion.ReadFrame
public import TetrominoDeposition.Shells.Insertion.ReadPoints
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ Tag)
open Graphical (Time)

def signal (b : Band) (x : Cell.Axis) (p : Probe) : Bool := by
  classical
  exact if p.valid b ∧ x.1 p.2.2 (p.1:ℝ).toNNReal < x.1 p.2.2 (p.2.1:ℝ).toNNReal then
    true else false

lemma signal_meas (b : Band) : Measurable (signal b) := by
  classical
  refine Measurable.of_eval fun p => ?_
  unfold signal
  refine Measurable.ite ?_ measurable_const measurable_const
  have hm : Measurable (fun x : Cell.Axis => x.1 p.2.2) := measurable_fst.eval
  exact (Graphical.test_const (p.valid b)).inter
    (measurableSet_lt hm.eval hm.eval)

def reader (b : Band) (o : Origin) (X : AxisZ) : Code :=
  decode b (signal b (frame o (axis X)))

lemma reader_meas (b : Band) : Measurable (uncurry (reader b)) :=
  (decode_meas b).comp ((signal_meas b).comp (frame_meas.comp
    (measurable_fst.prodMk (read_axis_meas.comp measurable_snd))))

lemma reader_meas_at (b : Band) (o : Origin) : Measurable (reader b o) :=
  (reader_meas b).comp (measurable_const.prodMk measurable_id)

lemma read_signal (b : Band) (o : Origin) {X : AxisZ} (hx : RegularAxis X)
    {d : Code} (hd : ∀ t z, Holds d t z ↔ InBand b o X t z) :
    signal b (frame o (axis X)) = bits b d := by
  classical
  rw [frame_eq o hx]
  funext p
  apply Bool.eq_iff_iff.mpr
  rw [bits_true,signal,probe_yes]
  refine and_congr_right fun hv => ?_
  rw [read_increase hx _ _ _ hv.1.le hv.2.1.le]
  refine exists_congr fun t => and_congr_right fun ht => ?_
  rw [hd]
  exact ⟨fun h => ⟨⟨hv.1.trans ht.1,ht.2.trans_lt hv.2.2.1⟩,hv.2.2.2,h⟩,fun h => h.2.2⟩

lemma reader_extract : Extraction reader := by
  intro b _
  refine ⟨reader_meas b,fun o X hx => ?_⟩
  obtain ⟨d,hd,he⟩ := read_code b o hx
  have h : reader b o X = d := by
    rw [reader,read_signal b o hx he,decode_bits hd]
  refine ⟨h.symm ▸ hd,?_,read_store hx,?_⟩
  · rw [h]
    exact he
  · rw [reader,reader,frame_eq o hx,frame_origin,axis_store]

end TetrominoDeposition.Shells.Insertion
