/-
Le Chen. T:sh-order, I4a, following SQ1 Q4f. Events on the upright field and independence
of slabs. Book, Chapter 20. Adapted from Sh/Scales/PathField.lean for the upright bar (move
reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.PathScan

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightScales.Path

open Graphical Cell

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {T p τ : Time} {v B h C c z w D : ℝ}

abbrev Past (a : Time) :=
  ℤ → {w : Window // w.val.2 ≤ a} → (ℤ → ℝ) × (EndFixed → ℝ → ℝ)

def past (a : Time) (X : AnchorField) : Past a := fun i w => X i w.val

def later (a : Time) (X : AnchorField) : AnchorField := fun i w => X i (moveWindow a w)

def field (N : Ω → Counts) (ω : Ω) := anchorField (3/4) (N ω)

lemma fields (I : AnchorLayer.{u}) (H : Clocks P N) :
    (∀ᵐ ω ∂P, good (N ω)) ∧
    (∀ i, IdentDistrib (fun ω => shift i (field N ω)) (field N) P P) ∧
    (∀ a, IdentDistrib (fun ω => later a (field N ω)) (field N) P P) ∧
    (∀ a, IndepFun (fun ω => past a (field N ω)) (fun ω => later a (field N ω)) P) := by
  have hl := I.2.2.2.2.1 (3/4) (by constructor <;> norm_num) Ω P N H
  refine ⟨(I.1.2 Ω P N H).mono fun _ h => h.1, hl.1, hl.2.1, fun a => ?_⟩
  have hi := (I.2.2.2.2.2.1 (3/4) (by constructor <;> norm_num) Ω P N H).1 a
  exact hi.1.comp measurable_snd measurable_snd

omit [IsProbabilityMeasure P] in
lemma eq_law {α : Type*} [MeasurableSpace α] {X Y : Ω → α}
    (he : IdentDistrib X Y P P) {A : Set α} (ha : MeasurableSet A) :
    P.real (X ⁻¹' A) = P.real (Y ⁻¹' A) :=
  congrArg ENNReal.toReal (he.measure_mem_eq ha)

lemma mono_ae {S U : Set Ω} (h : ∀ᵐ ω ∂P, ω ∈ S → ω ∈ U) :
    P.real S ≤ P.real U :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)

def flat (t : Time) (i : ℤ) (X : AnchorField) := (X i (initialWindow t)).2 .output 0

lemma flat_m (t : Time) (i : ℤ) : Measurable (flat t i) := by
  unfold flat
  fun_prop

lemma flat_run {n : Counts} (hn : good n) (t : Time) (i : ℤ) :
    flat t i (anchorField (3/4) n) = run (3/4) n full 0 0 t i :=
  flat_score_eq_run hn t i

/-- The extra comparison with zero excludes the missing-value sentinel -1,
including when the proposed lower bound is negative. -/
def hit (t : Time) (x y : ℤ) (d : ℝ) : Set AnchorField :=
  {X | max 0 d ≤ (X y (initialWindow t)).1 (x-y)}

lemma hit_m (t : Time) (x y : ℤ) (d : ℝ) : MeasurableSet (hit t x y d) :=
  measurableSet_le measurable_const (by fun_prop)

lemma hit_iff {n : Counts} (hn : good n) (a t : Time) (x y : ℤ) (d : ℝ) :
    later a (anchorField (3/4) n) ∈ hit t x y d ↔
    (d : WithBot ℝ) ≤ best (3/4) n full a (a+t) x y := by
  simp only [hit,mem_ofPred_eq,later,anchorField,pairValue,moveWindow,initialWindow,
    add_zero,add_sub_cancel]
  by_cases he : best (3/4) n full a (a+t) x y = ⊥
  · rw [he]
    simp [max_le_iff]
  obtain ⟨b,hb,l,_,rfl⟩ := optimal hn (le_add_of_nonneg_right bot_le) he
  have hq := (mul_nonneg (by norm_num : (0:ℝ) ≤ 3/4) (Nat.cast_nonneg (α := ℝ) l.length)).trans
    (reward_bounds (by constructor <;> norm_num) l).1
  rw [hb]
  simp [max_le_iff,hq]

lemma hit_zero {n : Counts} (hn : good n) (t : Time) (x y : ℤ) (d : ℝ) :
    anchorField (3/4) n ∈ hit t x y d ↔ (d : WithBot ℝ) ≤ best (3/4) n full 0 t x y := by
  have e : later 0 (anchorField (3/4) n) = anchorField (3/4) n := by
    funext i w
    simp [later,moveWindow]
  simpa only [e,zero_add] using hit_iff hn 0 t x y d

def box (w : ℝ) : Finset ℤ :=
  (Finset.Icc (-⌈w⌉) ⌈w⌉).filter fun i : ℤ => |(i : ℝ)| ≤ w

lemma box_mem {x : ℤ} : x ∈ box w ↔ |(x : ℝ)| ≤ w := by
  rw [box,Finset.mem_filter,Finset.mem_Icc, and_iff_right_of_imp]
  intro hx
  have h := abs_le.mp (hx.trans (Int.le_ceil w))
  exact_mod_cast h

def nearby (p : Time) (w b : ℝ) : Set AnchorField :=
  ⋃ x : box w, hit p x.val 0 b

lemma nearby_m (p : Time) (w b : ℝ) : MeasurableSet (nearby p w b) :=
  MeasurableSet.iUnion fun _ => hit_m _ _ _ _

lemma upper (I : AnchorLayer.{u}) (H : Clocks P N)
    (ht : Tails.{u} v T B h C c) (hB : 0 < B) (hh : 0 < h) (hz : 1 ≤ z) :
    P.real {ω | z * B < flat T 0 (field N ω) - T * v} ≤ C * Real.exp (-(c * z)) := by
  refine le_trans (mono_ae ?_) ((ht Ω P N H z hz).1 {0} ?_)
  · filter_upwards [(fields I H).1] with ω hn hω
    change z * B < flat T 0 (anchorField (3/4) (N ω)) - T * v at hω
    rw [flat_run hn] at hω
    obtain ⟨x,a,ha,he⟩ := (run_best (3/4) full hn (show (0 : Time) ≤ T from bot_le) 0 0).2
    rw [Pi.zero_apply,zero_add] at he
    refine ⟨T,le_rfl,0,rfl,x,a,by rwa [tsub_self],?_⟩
    exact (he ▸ hω : z * B < a - T * v).trans_le
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (abs_nonneg _)))
  · rintro i rfl j rfl
    simpa using (div_pos hB hh).le

end TetrominoDeposition.Sh.UprightScales.Path
