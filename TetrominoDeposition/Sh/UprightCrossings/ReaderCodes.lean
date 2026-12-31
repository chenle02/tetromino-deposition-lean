/-
Le Chen. T:sh-order, I13e–g. D3. Countable cuts and checked histories with moving
endpoints. Book, Chapter 20. Adapts Sh.AnchorCrossings.ReaderCodes.
-/
module

public import TetrominoDeposition.Sh.UprightCrossingsTarget
public import TetrominoDeposition.Shells.Transfers.ReadChecked
public import TetrominoDeposition.Shells.Interior.CertFinite

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped Classical
namespace TetrominoDeposition.Sh.Upright.Crossing.Reader

open Shells Shells.Diameter
open Cell (AxisZ Tag)
open Shells.Lines (Clock Datum Adds)

open Graphical (test_const test_exists test_forall test_imp)

/-- Include both strip faces, rational times and all actual launches.
At each of these times allow either ordinary layer. -/
abbrev Stamp := Bool ⊕ ℚ ⊕ Occurrence
abbrev Mark := Bool × Stamp

def stamp (q : Strip) : Stamp → AxisZ → ℝ
  | .inl false, _ => q.a
  | .inl true, _ => q.a+q.d*q.r
  | .inr (.inl x), _ => x
  | .inr (.inr j), Y => j.stamp Y

def cut (q : Strip) : Mark → AxisZ → Layer
  | (false,j), Y => before (stamp q j Y)
  | (true,j), Y => after (stamp q j Y)

abbrev left : Mark := (false,.inl false)
abbrev right : Mark := (false,.inl true)

variable (q : Strip)

lemma stamp_meas (j : Stamp) : Measurable (stamp q j) := by
  rcases j with (_|_)|x|j
  · exact measurable_const
  · exact measurable_const
  · exact measurable_const
  · exact j.stamp_meas

lemma cut_meas (a : Mark) : LayerRead (cut q a) := by
  rcases a with ⟨(_|_),j⟩
  · exact layer_before (stamp_meas q j)
  · exact layer_after (stamp_meas q j)

lemma cut_layer (a : Mark) (Y : AxisZ) : IsLayer none (cut q a Y) := by
  rcases a with ⟨(_|_),j⟩
  · exact .inl rfl
  · exact .inr (.inl rfl)

abbrev times (Y : AxisZ) := range (fun j => stamp q j Y)

lemma cut_time (a : Mark) (Y : AxisZ) : time (cut q a Y) ∈ times q Y := by
  rcases a with ⟨(_|_),j⟩ <;> exact ⟨j,rfl⟩

lemma cut_of_time {Y : AxisZ} {c : Layer} (hc : IsLayer none c)
    (ht : time c ∈ times q Y) : ∃ a, cut q a Y = c := by
  obtain ⟨j,hj⟩ := ht
  rcases hc with h|h|h
  · exact ⟨(false,j),(congrArg before hj).trans h.symm⟩
  · exact ⟨(true,j),(congrArg after hj).trans h.symm⟩
  · exact (h.1 rfl).elim

lemma launch_time {Y : AxisZ} (hY : RegularAxis Y) {t : ℝ} {z : Tag}
    (h : Launch Y t z) : t ∈ times q Y := by
  obtain ⟨j,_,hj,_⟩ := occurrence_of_launch hY h
  exact ⟨.inr (.inr j),hj⟩

def path (a b : Mark) (i : Script) (Y : AxisZ) :=
  readHistory (cut q a Y) (cut q b Y) i Y

variable (a b : Mark) (i : Script)

lemma path_site {c : AxisZ → Layer} (hc : LayerRead c) :
    Measurable (fun Y => (path q a b i Y).site (c Y)) :=
  read_site (before 0) (after 0) i hc

lemma path_cost : Measurable (fun Y => cost q.v (path q a b i Y)) := by
  have hm : Measurable (fun Y => Upright.pay (path q a b i Y)) := by
    have he : ∀ Y, Upright.pay (path q a b i Y) = Upright.pay (path q a b i 0) := by
      intro Y
      simp only [Upright.pay,Bar.historyReward,path,readHistory,List.map_map]
      rfl
    rw [show (fun Y => Upright.pay (path q a b i Y)) =
        fun _ => Upright.pay (path q a b i 0) from funext he]
    exact measurable_const
  exact (measurable_const.mul ((cut_meas q b).1.sub (cut_meas q a).1)).sub hm

private lemma path_due (j : Occurrence) :
    MeasurableSet {Y | Due (path q a b i Y) j Y} := by
  have hc := layer_before j.stamp_meas
  exact j.active_meas.inter (((cut_meas q a).le hc).inter
    (((layer_after j.stamp_meas).le (cut_meas q b)).inter
      (measurableSet_eq_fun (path_site q a b i hc) measurable_const)))

lemma path_checked : MeasurableSet {Y | Checked (path q a b i Y) Y} := by
  have hf : MeasurableSet {Y | ∀ d ∈ i.2.map (readDecision Y),
      d.Allowed ∧ ∃ j, Due (path q a b i Y) j Y ∧ Records d j Y} := by
    simp only [List.forall_mem_map]
    refine test_forall fun e => test_imp (test_const (e ∈ i.2)) ?_
    have hu : MeasurableSet {Y | (readDecision Y e).Allowed} := by
      simp only [readDecision,Decision.Allowed]
      exact test_const _
    exact hu.inter (test_exists fun j =>
      (path_due q a b i j).inter (Transfers.segment_records e j))
  have hl (c : Mark) : MeasurableSet {Y | IsLayer none (cut q c Y)} := by
    simp [cut_layer]
  exact (hl a).inter ((hl b).inter (((cut_meas q a).le (cut_meas q b)).inter
    ((Transfers.segment_order i.2).inter (hf.inter (test_forall fun j =>
      test_imp (path_due q a b i j) (Transfers.segment_report (j,j,i) j))))))

end TetrominoDeposition.Sh.Upright.Crossing.Reader
