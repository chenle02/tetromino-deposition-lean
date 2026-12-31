/- Le Chen. B2–B4. Square encounter readers at countably many layers, Chapter 20. -/
module

public import TetrominoDeposition.Sh.CutMass.Grid
public import TetrominoDeposition.Shells.Diameter.ReadPair

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius)

universe u

namespace Pairs

open Diameter CuttingPlanarity
open Anchor.Probe (Entry allowed value)

variable {d : Data} {m : Counts} {h : ℝ} {A : Sources}

def input (d : Data) (m : Counts) : Anchor.Probe.Input := (m,(d.T,false),(0,true),(0,true))

def play (d : Data) (i : Script) (m : Counts) : History :=
  readHistory (pre d.T) (post 0) i (axis m)

def close (d : Data) (A : Sources) (h : ℝ) (i : Entry A) (m : Counts) : Prop :=
  allowed A (input d m) i ∧
    ∀ j : Entry A, allowed A (input d m) j → value A j ≤ value A i + h

lemma close_meas (d : Data) (A : Sources) (h : ℝ) (i : Entry A) :
    MeasurableSet {m | close d A h i m} := by
  have ha (j : Entry A) : MeasurableSet {m | allowed A (input d m) j} :=
    ((Anchor.Probe.valid_meas j.2).preimage (show Measurable (input d) from
      measurable_id.prodMk measurable_const)).inter (test_const _)
  exact (ha i).inter (test_forall fun j => test_imp (ha j) (test_const (value A j ≤ value A i + h)))

lemma near_iff (hm : good m) (p : History) :
    d.nearWinner m A h p ↔ ∃ i : Entry A, close d A h i m ∧ play d i.2 m = p := by
  have hs : Span (pre d.T) (post 0) :=
    ⟨(span_instant d.T).1,(span_instant 0).2.1,(pre_le_post d.T).trans (post_zero _),le_rfl⟩
  obtain ⟨M,hM⟩ := totals_max hm A hs
  have he : Vacancy.maximum m d.T A = M := hM.csSup_eq
  constructor
  · rintro ⟨hp,v,hv,hlo,hhi⟩
    obtain ⟨i,hi,hi',heq⟩ := Anchor.Probe.complete (z := input d m) hm hp hv
    refine ⟨i,⟨hi,?_⟩,hi'⟩
    intro j hj
    have hj' : value A j ≤ M := hM.2 ⟨play d j.2 m, Anchor.Probe.sound (z := input d m) (i := j) hm hj⟩
    rw [heq]
    linarith only [hj',he,hhi]
  · rintro ⟨i,⟨hi,hj⟩,rfl⟩
    obtain ⟨hp,hf⟩ := Anchor.Probe.sound (z := input d m) (i := i) hm hi
    refine ⟨hp,value A i,hf,?_⟩
    rw [he]
    obtain ⟨q,hq,hf'⟩ := hM.1
    obtain ⟨j,hj',_,heq⟩ := Anchor.Probe.complete (z := input d m) hm hq hf'
    exact ⟨sub_nonneg.mpr (hM.2 ⟨play d i.2 m,hp,hf⟩),sub_le_iff_le_add'.mpr (heq ▸ hj j hj')⟩

/-- For the separating test a probe strictly earlier than the queried
layer suffices whenever the last pair of sites was already in force. -/
def distinct (d : Data) (i j : Script) (c : Cell.AxisZ → Layer) (m : Counts) : Prop :=
  ∀ k : Diameter.Probe, let a := probe (pre d.T) (post 0) k (axis m)
    pre d.T ≤ a → a ≤ c (axis m) → (play d i m).site a ≠ (play d j m).site a

lemma distinct_meas (d : Data) (i j : Script) {c : Cell.AxisZ → Layer} (hc : LayerRead c) :
    MeasurableSet {m | distinct d i j c m} := by
  apply test_forall
  intro k
  have hr := probe_read (pre d.T) (post 0) k
  exact test_imp (((layer_const _).le hr).preimage axis_meas)
    (test_imp ((hr.le hc).preimage axis_meas)
      ((measurableSet_eq_fun ((read_site _ _ i hr).comp axis_meas)
        ((read_site _ _ j hr).comp axis_meas)).compl))

lemma distinct_iff {i j : Script} {c : Cell.AxisZ → Layer} (hm : good m)
    (hp : path m (pre d.T) (post 0) (play d i m))
    (hq : path m (pre d.T) (post 0) (play d j m)) :
    distinct d i j c m ↔
      ((play d i m).restrict (pre d.T) (c (axis m))).Apart
        ((play d j m).restrict (pre d.T) (c (axis m))) none := by
  have hi := (span_instant d.T).1
  have hj := (span_instant 0).2.1
  constructor
  · intro hn a ha
    have hw : a ∈ Icc (pre d.T) (c (axis m)) := ha.1.2
    obtain ⟨k,_,hl,hu,hp',hq'⟩ := probe_pair (axis_regular hm.1) hp.1 hq.1 hi hw.1 (post 0)
    apply hn k hl (hu.trans hw.2)
    rw [hp',hq',← site_piece hp.1.2.2.2.1 hw,← site_piece hq.1.2.2.2.1 hw]
    exact ha.2.2
  · intro hn k
    dsimp only
    intro hl hu he
    have hw : probe (pre d.T) (post 0) k (axis m) ∈ Icc (pre d.T) (c (axis m)) := ⟨hl,hu⟩
    have hk := probe_isLayer hi hj k (axis m)
    exact hn _ ⟨⟨hk,hw⟩,⟨hk,hw⟩,by
      rw [site_piece hp.1.2.2.2.1 hw,site_piece hq.1.2.2.2.1 hw]; exact he⟩

lemma finite (d : Data) (hm : good m) (h : ℝ) :
    {ix : Index | ∃ t ∈ Ico (ix.1 : ℝ) ((ix.1 : ℝ)+1), d.encounter m h t ix.2}.Finite := by
  let P := {p | path m (pre d.T) (post 0) p ∧ ∃ v, fromList d.A p v}
  have hp : P.Finite := offered_finite hm _ _ _
  have hf := hp.biUnion (fun p _ => (Set.finite_Iic p.steps.length).image (Cell.tracedSites p.word p.start))
  refine ((Set.finite_Icc (0:ℤ) ⌈(d.T : ℝ)⌉).prod hf).subset ?_
  rintro ix ⟨t,ht,ht',e,p,q,⟨hp,v,hv,_⟩,_,hx,_⟩
  have hl : (0:ℤ) ≤ ix.1 := by
    have h' : ((-1:ℤ):ℝ) < ix.1 := by push_cast; linarith [ht.2,ht'.1]
    have : (-1:ℤ) < ix.1 := by exact_mod_cast h'
    omega
  exact ⟨⟨hl,(Int.lt_ceil.mpr (ht.1.trans_lt ht'.2)).le⟩,
    Set.mem_iUnion₂.mpr ⟨p,⟨hp,v,hv⟩,_,(List.takeWhile_prefix _).length_le,hx⟩⟩

end Pairs

end TetrominoDeposition.Sh.Cuts.Parts
