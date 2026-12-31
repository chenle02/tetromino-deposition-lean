/-
Le Chen. I4b, following SQ1 Q5d(c). Restricted words and independent spatial trials.
Adapted from this project’s Ages modules, GapConfinedDef, GapConfinedTest, GapConfinedTime,
GapConfinedRegion, GapConfinedReflect, GapConfinedCopies, GapConfined, KernelLaw. Adapted from
Sh/Decay/NoRow/Confined.lean for the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightSecants.Decay.NoRow.Setup
public import TetrominoDeposition.Cell.FreshClosure
public import TetrominoDeposition.Ages.GapConfinedSites
public import TetrominoDeposition.Ages.GapConfinedReflect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightSecants.Decay.NoRowProof

open Graphical Cell
open Ages (repin)
open Speed (grad)

universe v

namespace Diagram

open Ages.Diagram (confined)
open Ages.Diagram.Confined (arrive_meas word word_meas word_iff both Tracks cut cut_meas
  cut_tracks sites readAt readAt_meas read_tracks center center_bound sites_disjoint neg_trace)

section

variable {Ω : Type*} [MeasurableSpace Ω]

def boxReward (X : Diagram Ω) (a t W b : ℝ) (pos : Bool) : Set Ω :=
  {ω | ∃ x y : ℤ, |(x:ℝ)| ≤ W ∧ |(y:ℝ)| ≤ W ∧ (if pos then y ≤ x else x ≤ y) ∧
    ∃ (cs : List ℤ) (k : ℤ), Route (X.N ω) (marks full) (X.slab a t).val.1 y
      (Ioc (X.slab a t).val.1 (X.slab a t).val.2) cs x k ∧
      confined W cs y ∧ b ≤ reward (3/4) cs}

end

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {a t : ℝ}

def shiftedRecord (X : Diagram Ω) (a t : ℝ) (z : ℤ) (ω : Ω) (i : Tag) :=
  cut (X.physical a) (X.physical t) (X.N ω,full) (i.1+z,i.2)

lemma KernelInput.shifted_law (_hk : X.KernelInput) (a : ℝ) (_ha : 0 ≤ a) (t : ℝ)
    (_ht : 0 ≤ t) (z : ℤ) :
    IdentDistrib (X.shiftedRecord a t z)
      (through (fun _ => X.physical t) ∘ clocksOf X.N (fun _ => full)) X.law X.law := by
  have hm : Measurable (fun n : Counts => cut (X.physical a) (X.physical t) (n,full)) :=
    (cut_meas _ _).comp (measurable_id.prodMk measurable_const)
  exact ((Anchor.shift_same X.clocks z).comp hm).trans
    ((restart_law (Anchor.full_marked X.clocks) (fun _ => X.physical a)).comp (through_meas _))

section

namespace Confined

def event (T : Time) (W b : ℝ) (pos : Bool) : Set ClockField :=
  {F | ∃ x y : ℤ, |(x:ℝ)| ≤ W ∧ |(y:ℝ)| ≤ W ∧ (if pos then y ≤ x else x ≤ y) ∧
    ∃ (cs : List ℤ) (k : ℤ), word F T cs y (Ioc 0 T) x k ∧
      confined W cs y ∧ b ≤ reward (3/4) cs}

def shifted (n : Counts) (B : Bits) (a T : Time) (W b : ℝ) (pos : Bool) (z : ℤ) :=
  ∃ x y : ℤ, |(x:ℝ)| ≤ W ∧ |(y:ℝ)| ≤ W ∧ (if pos then y ≤ x else x ≤ y) ∧
    ∃ (cs : List ℤ) (k : ℤ), Route n (marks B) (a+0) (y+z) (Ioc (a+0) (a+T)) cs (x+z) k ∧
      confined W cs y ∧ b ≤ reward (3/4) cs

lemma event_meas (T : Time) (W b : ℝ) (pos : Bool) :
    MeasurableSet (event T W b pos) := by
  unfold event
  refine test_exists fun x => test_exists fun y => both (test_const _)
    (both (test_const _) (both (test_const _) (test_exists fun cs =>
      test_exists fun k => both ?_ (test_const _))))
  exact word_meas T cs x y k (fun _ => Ioc 0 T) fun i p => arrive_meas T i p measurableSet_Ioc

lemma event_iff {F : ClockField} {n : Counts} {B : Bits} {a T : Time}
    {W : ℝ} {z : ℤ} (h : Tracks F n B a T z W) (hn : regular n) (b : ℝ) (pos : Bool) :
    F ∈ event T W b pos ↔ shifted n B a T W b pos z := by
  constructor
  · rintro ⟨x,y,hx,hy,hs,cs,k,hw,hc,hq⟩
    exact ⟨x,y,hx,hy,hs,cs,k,(word_iff hn h hc Subset.rfl
      (moved_closed a 0 T)).mp hw,hc,hq⟩
  · rintro ⟨x,y,hx,hy,hs,cs,k,hw,hc,hq⟩
    exact ⟨x,y,hx,hy,hs,cs,k,(word_iff hn h hc Subset.rfl
      (moved_closed a 0 T)).mpr hw,hc,hq⟩

end Confined

end

namespace Confined

lemma tracks_record (X : Diagram Ω) (a t W : ℝ) (z : ℤ) (ω : Ω) :
    Tracks (X.shiftedRecord a t z ω) (X.N ω) full (X.physical a) (X.physical t) z W := by
  intro y _ e u hu
  simp only [shiftedRecord,cut,through,restart,min_eq_left hu,fieldOf,elapsed]

def test (X : Diagram Ω) (t W b : ℝ) (pos : Bool) :=
  event (X.physical t) W b pos

lemma test_meas (X : Diagram Ω) (t W b : ℝ) (pos : Bool) :
    MeasurableSet (test X t W b pos) := event_meas _ _ _ _

lemma box_test (X : Diagram Ω) (a t W b : ℝ) (pos : Bool) :
    X.boxReward a t W b pos =ᵐ[X.law] X.shiftedRecord a t 0 ⁻¹' test X t W b pos := by
  filter_upwards [regular_ae X.clocks] with ω hn
  have he := event_iff (tracks_record X a t W 0 ω) hn b pos
  simpa only [shifted,add_zero,boxReward,Set.mem_ofPred_eq,slab,moveWindow,initialWindow,
    Set.mem_preimage,test] using he.symm

end Confined

open Confined

lemma boxReward_null (hk : X.KernelInput) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (W b : ℝ) (pos : Bool) : NullMeasurableSet (X.boxReward a t W b pos) X.law :=
  ((hk.shifted_law a ha t ht 0).aemeasurable_fst.nullMeasurableSet_preimage
    (test_meas X t W b pos)).congr (box_test X a t W b pos).symm

lemma boxReward_law (hk : X.KernelInput) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (W b : ℝ) (pos : Bool) :
    X.law.real (X.boxReward a t W b pos) = X.law.real (X.boxReward 0 t W b pos) := by
  have hd := (hk.shifted_law a ha t ht 0).trans (hk.shifted_law 0 le_rfl t ht 0).symm
  unfold Measure.real
  rw [measure_congr (box_test X a t W b pos),measure_congr (box_test X 0 t W b pos)]
  exact congrArg ENNReal.toReal (hd.measure_mem_eq (test_meas X t W b pos))

namespace Confined

def observations (X : Diagram Ω) (a t W : ℝ) (z : ℤ) :=
  region (sites (X.physical a) (X.physical t) z W) ∘ clocksOf X.N (fun _ => full)

def accept (X : Diagram Ω) (a t W b : ℝ) (pos : Bool) (z : ℤ) :=
  readAt (X.physical a) z ⁻¹' test X t W b pos

lemma accept_meas (X : Diagram Ω) (a t W b : ℝ) (pos : Bool) (z : ℤ) :
    MeasurableSet (accept X a t W b pos z) :=
  readAt_meas _ _ (test_meas X t W b pos)

def trial (X : Diagram Ω) (a t W b : ℝ) (pos : Bool) (z : ℤ) :=
  observations X a t W z ⁻¹' accept X a t W b pos z

lemma trial_iff {ω : Ω} (hn : regular (X.N ω)) (a t W b : ℝ) (pos : Bool) (z : ℤ) :
    ω ∈ trial X a t W b pos z ↔ shifted (X.N ω) full (X.physical a) (X.physical t)
      W b pos z :=
  event_iff (read_tracks _ _ _ _ _ _) hn _ _

lemma trial_record (X : Diagram Ω) (a t W b : ℝ) (pos : Bool) (z : ℤ) :
    trial X a t W b pos z =ᵐ[X.law] X.shiftedRecord a t z ⁻¹' test X t W b pos := by
  filter_upwards [regular_ae X.clocks] with ω hn
  exact (trial_iff hn a t W b pos z).trans
    (event_iff (tracks_record X a t W z ω) hn b pos).symm

lemma trial_law (hk : X.KernelInput) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (W b : ℝ) (pos : Bool) (z : ℤ) :
    X.law.real (trial X a t W b pos z) = X.law.real (X.boxReward 0 t W b pos) := by
  have hd := (hk.shifted_law a ha t ht z).trans (hk.shifted_law 0 le_rfl t ht 0).symm
  unfold Measure.real
  rw [measure_congr (trial_record X a t W b pos z),measure_congr (box_test X 0 t W b pos)]
  exact congrArg ENNReal.toReal (hd.measure_mem_eq (test_meas X t W b pos))

end Confined

open Confined

lemma boxReward_reads (X : Diagram Ω) (a t W b : ℝ) (pos : Bool) :
    ∃ U : Set (Observation → ℕ), MeasurableSet U ∧
      X.boxReward a t W b pos =ᵐ[X.law] observations X a t W 0 ⁻¹' U :=
  ⟨_,accept_meas X a t W b pos 0,
    (box_test X a t W b pos).trans (trial_record X a t W b pos 0).symm⟩

namespace Confined

lemma neg_shift {n : Counts} {B : Bits} {a T : Time} {W b : ℝ} {pos : Bool}
    (h : shifted n B a T W b pos 0) :
    shifted (reflectCounts n) (reflectBits B) a T W b (!pos) 0 := by
  obtain ⟨x,y,hx,hy,hs,cs,k,hw,hc,hq⟩ := h
  refine ⟨-x,-y,by simpa using hx,by simpa using hy,?_,cs.map Neg.neg,k,?_,?_,by rwa [Anchor.reward_neg]⟩
  · cases pos <;> simpa using hs
  · simpa only [add_zero] using reflect_route hw
  · intro j
    simpa only [neg_trace,Int.cast_neg,abs_neg] using
      (show |(tracedSites cs y j : ℝ)| ≤ W from hc j)

lemma neg_cut {n : Counts} {B : Bits} (hn : regular n) (hr : regular (reflectCounts n))
    (a T : Time) (W b : ℝ) :
    cut a T (n,B) ∈ event T W b true ↔
      cut a T (reflectCounts n,reflectBits B) ∈ event T W b false := by
  rw [event_iff (cut_tracks _ _ _ _ _) hn, event_iff (cut_tracks _ _ _ _ _) hr]
  exact ⟨neg_shift,fun h => by
    simpa only [reflectCounts_twice,reflectBits_twice,Bool.not_false] using neg_shift h⟩

end Confined

open Confined

lemma boxReward_reflect (X : Diagram Ω) (a t W b : ℝ) :
    X.law.real (X.boxReward a t W b true) = X.law.real (X.boxReward a t W b false) := by
  let f := cut (X.physical a) (X.physical t)
  let g := fun ω => f (reflectCounts (X.N ω),reflectBits full)
  have hd := (spatial_record_law (Anchor.full_marked X.clocks)).comp (cut_meas (X.physical a) (X.physical t))
  have he (ω : Ω) : X.shiftedRecord a t 0 ω = f (X.N ω,full) := by
    funext i u
    simp only [f,shiftedRecord,add_zero,Prod.mk.eta,cut]
  have ht : X.shiftedRecord a t 0 ⁻¹' test X t W b true =ᵐ[X.law] g ⁻¹' test X t W b false := by
    filter_upwards [regular_ae X.clocks,regular_ae (Anchor.reflect_clocks X.clocks)] with ω hn hr
    rw [mem_preimage,he]
    exact neg_cut hn hr _ _ _ _
  have hf : X.shiftedRecord a t 0 = f ∘ (fun ω => (X.N ω,full)) := funext he
  unfold Measure.real
  rw [measure_congr (box_test X a t W b true),measure_congr (box_test X a t W b false),
    measure_congr ht,hf]
  exact congrArg ENNReal.toReal (hd.measure_mem_eq (test_meas X t W b false))

section

namespace Confined

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {a t W b p : ℝ}

lemma all_fail (_h : LineInput.{v}) (hk : X.KernelInput) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hW : 1 ≤ W) (b : ℝ) (n : ℕ) (pos : Bool) :
    X.law.real (⋂ i : Fin n, (trial X a t W b pos (center W i))ᶜ) =
      (1-X.law.real (X.boxReward 0 t W b pos))^n := by
  let A := fun i : Fin n => sites (X.physical a) (X.physical t) (center W i) W
  have hf := freshRegions 1 Ω X.law X.N (fun _ => full) (Anchor.full_marked X.clocks)
  obtain ⟨hm,hi⟩ := hf.2.1 (Fin n) A (sites_disjoint hW _ _)
  have he : X.law (⋂ i : Fin n, (trial X a t W b pos (center W i))ᶜ) =
      ∏ i : Fin n, X.law (trial X a t W b pos (center W i))ᶜ := by
    apply hi.meas_iInter
    exact fun i => ⟨_,(accept_meas X a t W b pos (center W i)).compl,rfl⟩
  have hc (i : Fin n) : X.law.real (trial X a t W b pos (center W i))ᶜ =
      1-X.law.real (X.boxReward 0 t W b pos) := by
    have htrial : MeasurableSet (trial X a t W b pos (center W i)) :=
      ((hm i).comp hf.1) (accept_meas X a t W b pos (center W i))
    rw [probReal_compl_eq_one_sub htrial,trial_law hk ha ht]
  rw [measureReal_def,he,ENNReal.toReal_prod]
  simp only [← measureReal_def,hc,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

lemma signed_lower (hp : p ≤ X.law.real
    (X.boxReward 0 t W b true ∪ X.boxReward 0 t W b false)) (pos : Bool) :
    p/2 ≤ X.law.real (X.boxReward 0 t W b pos) := by
  have hu := hp.trans (measureReal_union_le _ _)
  have he := X.boxReward_reflect 0 t W b
  cases pos <;> linarith

end Confined

end

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {a t W b p : ℝ}

lemma gap_confined_at (h : LineInput.{v}) (hk : X.KernelInput) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hW : 1 ≤ W) (hp : p ≤ X.law.real
      (X.boxReward 0 t W b true ∪ X.boxReward 0 t W b false)) (n : ℕ) (pos : Bool) :
    X.law.real {ω | ∃ x y : ℤ, |(x:ℝ)| ≤ (5*n+1)*W ∧ |(y:ℝ)| ≤ (5*n+1)*W ∧
      (if pos then y ≤ x else x ≤ y) ∧ ∃ q, X.HasScore a t 0 x y ω q ∧ b ≤ q}ᶜ ≤
      (1-p/2)^n := by
  refine le_trans ?_ ((all_fail h hk ha ht hW b n pos).le.trans
    (pow_le_pow_left₀ (sub_nonneg.mpr measureReal_le_one)
      (sub_le_sub_left (signed_lower hp pos) _) _))
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hk.1] with ω hω
  intro hnone
  refine mem_iInter.mpr fun i hi => hnone ?_
  obtain ⟨x,y,hx,hy,hs,cs,k,hw,_,hq⟩ :=
    (trial_iff hω.1.1 a t W b pos (center W i)).mp hi
  refine ⟨x+center W i,y+center W i,center_bound hW i hx,center_bound hW i hy,?_,?_⟩
  · cases pos <;> simpa using hs
  have hv : reward (3/4) cs ∈ valuesAt (3/4) (X.N ω) full (X.slab a t).val.1 (X.slab a t).val.2
      (x+center W i) (y+center W i) := ⟨cs,⟨k,hw⟩,rfl⟩
  have hle := le_best hω.1 (X.slab a t).property hv
  obtain ⟨m,hm⟩ := WithBot.ne_bot_iff_exists.mp
    (ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le hle))
  rw [← hm,WithBot.coe_le_coe] at hle
  refine ⟨_,⟨m,hm.symm,rfl⟩,?_⟩
  rw [zero_mul,add_zero]
  exact hq.trans hle

lemma gap_confined (h : LineInput.{v}) (hk : X.KernelInput) (ht : 0 ≤ t)
    (hW : 1 ≤ W) (hp : p ≤ X.law.real
      (X.boxReward 0 t W b true ∪ X.boxReward 0 t W b false)) (n : ℕ) (pos : Bool) :
    X.law.real {ω | ∃ x y : ℤ, |(x:ℝ)| ≤ (5*n+1)*W ∧ |(y:ℝ)| ≤ (5*n+1)*W ∧
      (if pos then y ≤ x else x ≤ y) ∧ ∃ q, X.HasScore 0 t 0 x y ω q ∧ b ≤ q}ᶜ ≤
      (1-p/2)^n :=
  gap_confined_at h hk le_rfl ht hW hp n pos

end

end Diagram

end TetrominoDeposition.Sh.UprightSecants.Decay.NoRowProof
