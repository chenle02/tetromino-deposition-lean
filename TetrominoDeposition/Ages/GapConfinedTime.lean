/-
Le Chen. The same confined trial has the same law on any deterministic slab. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapConfinedTest
public import TetrominoDeposition.Ages.SlabLaw
public import TetrominoDeposition.Cell.Field

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter

namespace TetrominoDeposition.Ages.Diagram

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {a t : ℝ}

namespace Confined

def cut (a T : Time) (p : Counts × Bits) : ClockField :=
  through (fun _ => T) (restart (fun _ => a) (fieldOf p.1 p.2))

lemma cut_meas (a T : Time) : Measurable (cut a T) := by
  have hm : Measurable (fun p : Counts × Bits => fieldOf p.1 p.2) :=
    Measurable.of_eval fun i => (stream_measurable i.2).eval
  exact (through_meas _).comp ((restart_meas _).comp hm)

lemma cut_tracks (n : Counts) (B : Bits) (a T : Time) (W : ℝ) :
    Tracks (cut a T (n,B)) n B a T 0 W := by
  intro y _ e u hu
  simp only [cut,through,restart,min_eq_left hu,fieldOf,elapsed,add_zero]

lemma tracks_record (X : Diagram Ω) (a t W : ℝ) (z : ℤ) (ω : Ω) :
    Tracks (X.shiftedRecord a t z ω) (X.N ω) (X.B ω) (X.physical a) (X.physical t) z W := by
  intro y _ e u hu
  simp only [shiftedRecord,piece,through,restart,min_eq_left hu,fieldOf,elapsed]

def test (X : Diagram Ω) (t W b : ℝ) (pos : Bool) :=
  event (X.physical t) W b X.d (X.drift*t) pos

lemma test_meas (X : Diagram Ω) (t W b : ℝ) (pos : Bool) :
    MeasurableSet (test X t W b pos) := event_meas _ _ _ _ _ _

lemma box_test (X : Diagram Ω) (a t W b : ℝ) (pos : Bool) :
    X.boxReward a t W b pos =ᵐ[X.law] X.shiftedRecord a t 0 ⁻¹' test X t W b pos := by
  filter_upwards [regular_ae X.clocks.1] with ω hn
  have he := (tracks_record X a t W 0 ω).event_iff hn b X.d (X.drift*t) pos
  simpa only [shifted,add_zero,boxReward,Set.mem_ofPred_eq,slab,moveWindow,initialWindow,
    Set.mem_preimage,test] using he.symm

end Confined

open Confined

lemma boxReward_null (hk : X.KernelInput) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (W b : ℝ) (pos : Bool) : NullMeasurableSet (X.boxReward a t W b pos) X.law :=
  ((hk.2.1 a ha t ht 0).aemeasurable_fst.nullMeasurableSet_preimage
    (test_meas X t W b pos)).congr (box_test X a t W b pos).symm

lemma boxReward_law (hk : X.KernelInput) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (W b : ℝ) (pos : Bool) :
    X.law.real (X.boxReward a t W b pos) = X.law.real (X.boxReward 0 t W b pos) := by
  have hd := (hk.2.1 a ha t ht 0).trans (hk.2.1 0 le_rfl t ht 0).symm
  unfold Measure.real
  rw [measure_congr (box_test X a t W b pos),measure_congr (box_test X 0 t W b pos)]
  exact congrArg ENNReal.toReal (hd.measure_mem_eq (test_meas X t W b pos))

end TetrominoDeposition.Ages.Diagram
