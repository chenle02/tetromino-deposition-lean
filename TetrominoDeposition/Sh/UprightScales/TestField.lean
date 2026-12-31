/-
Le Chen. I4a, following SQ1 Q4b. Read deterministic slabs and cut events, Chapter 20.
Adapted for the anchor field from this project's Ages modules, ClockEvent, ClockCut,
ReadScore, ScoreLaw and CrossLaw. Adapted from Sh/Scales/TestField.lean for the upright bar
(move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.TestSlab
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightScales.Path

open Graphical Cell

universe v

namespace Diagram

section
variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}

open Cell

def Reads (X : Diagram Ω) (Y : Ω → AnchorField) (A : Set Ω) : Prop :=
  ∃ U : Set AnchorField, MeasurableSet U ∧ A =ᵐ[X.law] Y ⁻¹' U

variable {Y Z : Ω → AnchorField} {A B : Set Ω}

lemma Reads.congr (h : X.Reads Y A) (he : B =ᵐ[X.law] A) : X.Reads Y B := by
  obtain ⟨U,hU,hu⟩ := h
  exact ⟨U,hU,he.trans hu⟩

lemma Reads.nullSet (h : X.Reads Y A) (hy : AEMeasurable Y X.law) : NullMeasurableSet A X.law := by
  obtain ⟨U,hU,hu⟩ := h
  exact (hy.nullMeasurableSet_preimage hU).congr hu.symm

lemma Reads.inter (h : X.Reads Y A) (h' : X.Reads Y B) : X.Reads Y (A ∩ B) := by
  obtain ⟨U,hU,hu⟩ := h
  obtain ⟨V,hV,hv⟩ := h'
  exact ⟨U ∩ V,hU.inter hV,hu.inter hv⟩

lemma Reads.compl (h : X.Reads Y A) : X.Reads Y Aᶜ := by
  obtain ⟨U,hU,hu⟩ := h
  exact ⟨Uᶜ,hU.compl,hu.compl⟩

lemma Reads.union (h : X.Reads Y A) (h' : X.Reads Y B) : X.Reads Y (A ∪ B) := by
  obtain ⟨U,hU,hu⟩ := h
  obtain ⟨V,hV,hv⟩ := h'
  exact ⟨U ∪ V,hU.union hV,hu.union hv⟩

lemma reads_iUnion {ι : Type*} [Countable ι] {S : ι → Set Ω} (h : ∀ i, X.Reads Y (S i)) :
    X.Reads Y (⋃ i, S i) := by
  choose U hU hu using h
  refine ⟨⋃ i, U i,MeasurableSet.iUnion hU,?_⟩
  rw [preimage_iUnion]
  exact EventuallyEqSet.countable_iUnion hu

lemma reads_exists {ι : Type*} [Countable ι] {P : ι → Ω → Prop}
    (h : ∀ i, X.Reads Y {ω | P i ω}) : X.Reads Y {ω | ∃ i, P i ω} := by
  rw [ofPred_exists]
  exact reads_iUnion h

lemma reads_bex {ι : Type*} {F : Finset ι} {P : ι → Ω → Prop}
    (h : ∀ i ∈ F, X.Reads Y {ω | P i ω}) : X.Reads Y {ω | ∃ i ∈ F, P i ω} := by
  have he : {ω | ∃ i ∈ F, P i ω} = {ω | ∃ i : F, P i ω} := by ext; simp
  rw [he]
  exact reads_exists fun i => h i i.property

lemma Reads.restrict (h : X.Reads Y A) (P : Prop) : X.Reads Y {ω | ω ∈ A ∧ P} := by
  by_cases hp : P
  · simp only [hp,and_true]
    exact h
  simp only [hp,and_false,ofPred_false]
  exact ⟨∅,MeasurableSet.empty,Eventually.of_forall fun _ => Iff.rfl⟩

lemma Reads.indep (h : X.Reads Y A) (h' : X.Reads Z B) (hi : IndepFun Y Z X.law) :
    X.law.real (A ∩ B) = X.law.real A * X.law.real B := by
  obtain ⟨U,hU,hu⟩ := h
  obtain ⟨V,hV,hv⟩ := h'
  unfold Measure.real
  rw [measure_congr (hu.inter hv),measure_congr hu,measure_congr hv,
    hi.measure_inter_preimage_eq_mul _ _ hU hV,ENNReal.toReal_mul]

end

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {Y : Ω → AnchorField}
  {a p t : ℝ}

def clip (t : Time) (w : Window) : {w : Window // w.val.2 ≤ t} :=
  if ht : w.val.2 ≤ t then ⟨w,ht⟩ else ⟨initialWindow 0,bot_le⟩

def past (X : Diagram Ω) (t : ℝ) (ω : Ω) : AnchorField :=
  fun z w => anchorField (3/4) (X.N ω) z (clip (X.physical t) w).val

def future (X : Diagram Ω) (t : ℝ) (ω : Ω) : AnchorField :=
  fun z w => anchorField (3/4) (X.N ω) z (moveWindow (X.physical t) w)

lemma clock_cut (X : Diagram Ω) (h : LineInput.{v}) (t : ℝ) :
    AEMeasurable (X.past t) X.law ∧ AEMeasurable (X.future t) X.law ∧
      IndepFun (X.past t) (X.future t) X.law := by
  obtain ⟨hi,hd⟩ := (h.1.2.2.2.2.2.1 (3/4) (by constructor <;> norm_num) Ω X.law X.N X.clocks).1 (X.physical t)
  have hm : AEMeasurable (fun ω => anchorField (3/4) (X.N ω)) X.law :=
    measurable_snd.comp_aemeasurable hd.aemeasurable_snd
  have hp : Measurable (fun Z : AnchorField => (fun z w =>
      Z z (clip (X.physical t) w).val : AnchorField)) :=
    Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_id.eval.eval
  refine ⟨hp.comp_aemeasurable hm,measurable_snd.comp_aemeasurable hd.aemeasurable_fst,?_⟩
  let pastField := ℤ → {w : Window // w.val.2 ≤ X.physical t} → (ℤ → ℝ) × (EndFixed → ℝ → ℝ)
  let read := fun A : Counts × pastField => (fun z w => A.2 z (clip (X.physical t) w) : AnchorField)
  have mr : Measurable read :=
    Measurable.of_eval fun z => Measurable.of_eval fun w =>
      (measurable_pi_apply (clip (X.physical t) w)).comp ((measurable_pi_apply z).comp measurable_snd)
  exact hi.comp mr measurable_snd

def Sees (X : Diagram Ω) (Y : Ω → AnchorField) (a p : ℝ) : Prop :=
  ∃ w, ∀ ω z, Y ω z w = anchorField (3/4) (X.N ω) z (X.slab a p)

lemma past_sees (X : Diagram Ω) (_h : LineInput.{v}) (ha : 0 ≤ a) (hp : 0 ≤ p)
    (ht : a+p ≤ t) : X.Sees (X.past t) a p := by
  have h : (X.slab a p).val.2 ≤ X.physical t :=
    (X.slab_finish ha hp).le.trans (X.physical_mono ht)
  exact ⟨X.slab a p,fun ω z => by simp only [past,clip,dite_eq_left h]⟩

lemma future_sees (X : Diagram Ω) (_h : LineInput.{v}) (_hk : X.KernelInput)
    (ht : 0 ≤ t) (ha : t ≤ a) (p : ℝ) : X.Sees (X.future t) a p := by
  have h : X.physical t + X.physical (a-t) = X.physical a := by
    rw [← X.physical_add ht (sub_nonneg.mpr ha), add_sub_cancel]
  have e : moveWindow (X.physical t) (X.slab (a-t) p) = X.slab a p := by
    apply Subtype.ext
    simp only [slab, moveWindow, ← add_assoc,h]
  exact ⟨X.slab (a-t) p,fun ω z => by rw [future,e]⟩

lemma Sees.weight (hs : X.Sees Y a p) (x y : ℤ) (k : ℕ) :
    X.Reads Y {ω | X.slabWeight a p x y ω = ↑((k:ℝ)/4)} := by
  obtain ⟨w,hw⟩ := hs
  let f := fun Z : AnchorField => (Z y w).1 (x-y)
  have hf : Measurable f := measurable_id.eval.eval.fst.eval
  refine ⟨_,hf (measurableSet_singleton ((k:ℝ)/4)),Eventually.of_forall fun ω => ?_⟩
  change X.slabWeight a p x y ω = ↑((k:ℝ)/4) ↔ (Y ω y w).1 (x-y) = ((k:ℝ)/4)
  rw [hw]
  simp only [anchorField,add_sub_cancel, pairValue,slabWeight]
  cases best (3/4) (X.N ω) full (X.slab a p).val.1 (X.slab a p).val.2 x y with
  | bot =>
    change (⊥ : WithBot ℝ) = ↑((k:ℝ)/4) ↔ (-1:ℝ) = (k:ℝ)/4
    simp [show (-1:ℝ) ≠ (k:ℝ)/4 by linarith [Nat.cast_nonneg (α := ℝ) k]]
  | coe b => exact WithBot.coe_inj

lemma Sees.test (hs : X.Sees Y a p) (hk : X.KernelInput) (_ha : 0 ≤ a) (_hp : 0 ≤ p)
    (w : ℝ) (x y : ℤ) (P : ℝ → Prop) :
    X.Reads Y {ω | ∃ b, X.HasScore a p w x y ω b ∧ P b} := by
  have ht : X.Reads Y {ω | ∃ k : ℕ, X.slabWeight a p x y ω = ↑((k:ℝ)/4) ∧
      P ((k:ℝ)/4 + w * ((x:ℝ) - y))} := reads_exists fun k => (hs.weight x y k).restrict _
  refine ht.congr ?_
  filter_upwards [hk.1] with ω hω
  constructor
  · rintro ⟨_,⟨k,hk',rfl⟩,hv⟩
    obtain ⟨cs,_,eq⟩ := ((best_coe hω.1 (X.slab a p).property).mp hk').1
    let j := 3 * cs.length + cs.count 0
    have e : k = (j:ℝ)/4 := by
      rw [eq,reward]
      unfold j
      push_cast
      ring
    exact ⟨j,by rwa [← e],by rwa [← e]⟩
  · rintro ⟨k,hk',hv⟩
    exact ⟨_,⟨(k:ℝ)/4,hk',rfl⟩,hv⟩

lemma Sees.score (hs : X.Sees Y a p) (hk : X.KernelInput) (ha : 0 ≤ a) (hp : 0 ≤ p)
    (w : ℝ) (y : ℤ) (P : ℝ → Prop) (hm : ∀ b c, b ≤ c → P b → P c) :
    X.Reads Y {ω | P (X.score a p w y ω)} := by
  have ht := reads_exists (P := fun x ω => ∃ b, X.HasScore a p w x y ω b ∧ P b)
    fun x => hs.test hk ha hp w x y P
  refine ht.congr ?_
  filter_upwards [hk.1] with ω hω
  constructor
  · intro h
    obtain ⟨x,hx⟩ := score_winner hω.1 hω.2 a p w y
    exact ⟨x,_,hx,h⟩
  · rintro ⟨_,_,hb,h⟩
    exact hm _ _ (hb.le_score hω.1 hω.2) h

variable (X)

lemma slab_zero (p : ℝ) : X.slab 0 p = initialWindow (X.physical p) := by
  apply Subtype.ext
  simp [slab,physical,moveWindow,initialWindow]

lemma score_zero (p u : ℝ) (y : ℤ) : X.score 0 p u y = Upright.field X.N (X.physical p) u y := by
  funext ω
  rw [score,X.slab_zero]
  rfl

lemma output_meas (i : ℤ) (w : Window) (a : ℝ) :
    Measurable (fun X : AnchorField => (X i w).2 .output a) :=
  (measurable_pi_apply a).comp ((measurable_pi_apply EndFixed.output).comp
    (measurable_snd.comp ((measurable_pi_apply w).comp (measurable_pi_apply i))))

lemma score_field_law (h : LineInput.{v}) (a : ℝ) (y : ℤ) :
    IdentDistrib (fun ω (p u : ℝ) (z : ℤ) => X.score a p u (z+y) ω)
      (fun ω (p u : ℝ) (z : ℤ) => X.score 0 p u z ω) X.law X.law := by
  let F := fun (S : AnchorField) (p u : ℝ) (z : ℤ) =>
    (S z (initialWindow (X.physical p))).2 .output u
  have mf : Measurable F :=
    Measurable.of_eval fun p => Measurable.of_eval fun u => Measurable.of_eval fun z =>
      output_meas z (initialWindow (X.physical p)) u
  have ms : Measurable (fun Z : AnchorField => shift y Z) :=
    Measurable.of_eval fun z => measurable_pi_apply (z+y)
  obtain ⟨hs,hr,_⟩ := h.1.2.2.2.2.1 (3/4) (by constructor <;> norm_num) Ω X.law X.N X.clocks
  have hi := ((hr (X.physical a)).comp (mf.comp ms)).trans ((hs y).comp mf)
  simp only [score,X.slab_zero]
  exact hi

lemma score_law (h : LineInput.{v}) (a p u : ℝ) (y : ℤ) :
    IdentDistrib (X.score a p u y) (X.score 0 p u 0) X.law X.law := by
  have hm : Measurable (fun S : ℝ → ℝ → ℤ → ℝ => S p u 0) :=
    measurable_id.eval.eval.eval
  simpa only [comp_def, zero_add] using (X.score_field_law h a y).comp hm

lemma score_integrable (h : LineInput.{v}) (a p u : ℝ) (y : ℤ) :
    Integrable (X.score a p u y) X.law := by
  refine (X.score_law h a p u y).integrable_iff.mpr ?_
  rw [X.score_zero]
  obtain ⟨_,hs⟩ := speed_laws h
  exact (hs Ω X.law X.N X.clocks).2.1 _ _ _

variable {e r : ℝ} {G : Finset ℝ}
def highAt (e w V B : ℝ) (F : Finset ℤ) (p : ℝ) : Set Ω :=
  {ω | ∃ y ∈ F, B < X.score (e-p) p w y ω - p*V}

lemma move_suffix_slab (hp : p ≤ e) (hr : 0 ≤ r) :
    moveWindow (X.physical r) (X.slab (e-p) p) = X.slab (e+r-p) p := by
  rw [show e+r-p = r+(e-p) by ring]
  apply Subtype.ext
  simp only [slab, moveWindow, X.physical_add hr (sub_nonneg.mpr hp), add_assoc]

/-- Restart the entire field once, keeping the joint law across the grid. -/
lemma cross_field_law (h : LineInput.{v}) (hg : ∀ p ∈ G, p ∈ Icc 0 e)
    (hr : 0 ≤ r) (w : ℝ) :
    IdentDistrib (fun ω (p : G) (y : ℤ) => X.score (e-p) p w y ω)
      (fun ω (p : G) (y : ℤ) => X.score (e+r-p) p w y ω) X.law X.law := by
  let T := fun (S : AnchorField) (p : G) (y : ℤ) => (S y (X.slab (e-p) p)).2 .output w
  have mt : Measurable T :=
    Measurable.of_eval fun p => Measurable.of_eval fun y => output_meas y (X.slab (e-p) p) w
  have hj := ((h.1.2.2.2.2.1 (3/4) (by constructor <;> norm_num) Ω X.law X.N X.clocks).2.1
    (X.physical r)).comp mt
  have he : (fun ω (p : G) (y : ℤ) => X.score (e+r-p) p w y ω) =
      fun ω => T (X.future r ω) := by
    funext ω p y
    dsimp only [score,T,future,anchorField]
    rw [X.move_suffix_slab (hg p p.property).2 hr]
  rw [he]
  exact hj.symm

lemma cross_law (h : LineInput.{v}) (hg : ∀ p ∈ G, p ∈ Icc 0 e)
    (hr : 0 ≤ r) (w V B : ℝ) (F : Finset ℤ) :
    X.law.real (⋃ p : G, X.highAt e w V B F p) =
      X.law.real (⋃ p : G, X.highAt (e+r) w V B F p) := by
  let A := {Z : G → ℤ → ℝ | ∃ p : G, ∃ y ∈ F, B < Z p y - p*V}
  have hm : MeasurableSet A := by
    simp only [A, ofPred_exists, ofPred_and]
    exact MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun y =>
      (MeasurableSet.const _).inter (measurableSet_lt measurable_const (by fun_prop))
  have he (t : ℝ) : (⋃ p : G, X.highAt t w V B F p) =
      (fun ω (p : G) (y : ℤ) => X.score (t-p) p w y ω) ⁻¹' A := by
    ext ω
    simp only [highAt, A, mem_iUnion, mem_preimage, mem_ofPred_eq]
  rw [he, he]
  exact congrArg ENNReal.toReal ((X.cross_field_law h hg hr w).measure_mem_eq hm)

end Diagram

end TetrominoDeposition.Sh.UprightScales.Path
