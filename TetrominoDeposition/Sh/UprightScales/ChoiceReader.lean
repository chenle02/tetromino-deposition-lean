/-
Le Chen. I4a, following SQ1 Q4c. Read the two extreme near-optimal starts from counts
through r. The countable word reader is adapted from Ages/KernelReader. Adapted from
Sh/Scales/ChoiceReader.lean for the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.TestField
public import TetrominoDeposition.Ages.KernelAssociation
public import TetrominoDeposition.Cell.Colour
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh.UprightScales.Control

open Graphical Cell

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

open Ages.Diagram.Confined
open Ages.Diagram (confined_sum)
open Ages.Insert (tracks_field)
open scoped Classical

def stop (r : Time) (n : Counts) : Counts := fun i t => n i (min t r)

lemma stop_meas (r : Time) : Measurable (stop r) :=
  Measurable.of_eval fun i => Measurable.of_eval fun t =>
    (measurable_pi_apply (min t r)).comp (measurable_pi_apply i)

def okWord (r : Time) (x : ℤ) (cs : List ℤ) (n : Counts) : Prop :=
  ∃ q, word (fieldOf n full) r cs 0 (Ioc 0 r) x q

lemma okWord_meas (r : Time) (x : ℤ) (cs : List ℤ) :
    MeasurableSet {n | okWord r x cs n} := by
  have hm : Measurable fun n => fieldOf n full := by
    refine Measurable.of_eval fun i => ?_
    exact (measurable_pi_apply i.1).comp ((stream_measurable i.2).comp
      (measurable_id.prodMk measurable_const))
  simp only [okWord,ofPred_exists]
  exact MeasurableSet.iUnion fun q => hm
    (word_meas r cs x 0 q (fun _ => Ioc 0 r) fun i p => arrive_meas r i p measurableSet_Ioc)

lemma okWord_iff {n : Counts} (hn : regular n) (r : Time) (x : ℤ) (cs : List ℤ) :
    okWord r x cs (stop r n) ↔ ∃ q, Route n (marks full) 0 0 (Ioc 0 r) cs x q := by
  have ht (W : ℝ) : Tracks (fieldOf (stop r n) full) n full 0 r 0 W := by
    intro y hy e t ht
    rw [← tracks_field hn full r W y hy e t ht]
    simp only [fieldOf,stream,splitAt,stop,min_eq_left ht]
  exact exists_congr fun q => by
    simpa only [add_zero,zero_add] using
      word_iff (x := x) (k := q) hn (ht _) (confined_sum cs 0) Subset.rfl (moved_closed 0 0 r)

def candidate (r : Time) (B : ℝ) (n : Counts) (x : ℤ) : Prop :=
  ∃ cs, okWord r x cs n ∧
    ∀ (y : ℤ) ds, okWord r y ds n → reward (3/4) ds ≤ reward (3/4) cs+B

def near (r : Time) (B : ℝ) (n : Counts) (x : ℤ) : Prop :=
  ∃ a : ℝ, best (3/4) n full 0 r x 0 = ↑a ∧
    score (3/4) n full 0 (initialWindow r) .output 0 ≤ a+B

lemma candidate_meas (r : Time) (B : ℝ) (x : ℤ) :
    MeasurableSet {n | candidate r B n x} := by
  simp only [candidate,ofPred_exists,ofPred_and,ofPred_forall,imp_iff_not_or,ofPred_or]
  exact MeasurableSet.iUnion fun cs => (okWord_meas r x cs).inter
    (MeasurableSet.iInter fun y => MeasurableSet.iInter fun ds =>
      (okWord_meas r y ds).compl.union (MeasurableSet.const _))

variable {n : Counts} {r : Time} {B : ℝ}

lemma best_word (hn : good n) {x : ℤ} {a : ℝ} (ha : best (3/4) n full 0 r x 0 = ↑a) :
    ∃ cs, okWord r x cs (stop r n) ∧ a = reward (3/4) cs := by
  obtain ⟨cs,hc,e⟩ := ((best_coe hn bot_le).mp ha).1
  exact ⟨cs,(okWord_iff hn.1 _ _ _).mpr hc,e⟩

lemma words_bounded (hn : good n) {x : ℤ} {cs : List ℤ} (h : okWord r x cs (stop r n)) :
    ∃ a : ℝ, best (3/4) n full 0 r x 0 = ↑a ∧ reward (3/4) cs ≤ a := by
  have hl : ↑(reward (3/4) cs) ≤ best (3/4) n full 0 r x 0 :=
    le_best hn bot_le ⟨cs,(okWord_iff hn.1 _ _ _).mp h,rfl⟩
  obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt
    ((WithBot.bot_lt_coe _).trans_le hl))
  rw [← ha,WithBot.coe_le_coe] at hl
  exact ⟨_,ha.symm,hl⟩

lemma flat_max (hn : good n) (hd : exactDepth n) (r : Time) :
    IsGreatest {a : ℝ | ∃ x, best (3/4) n full 0 r x 0 = ↑a}
      (score (3/4) n full 0 (initialWindow r) .output 0) := by
  have h := score_max hn hd (ρ := 3/4) (by constructor <;> norm_num) full 0 (initialWindow r) .output 0
  simp only [offers,initialWindow,EndFixed.start,EndFixed.finish,zero_add,zero_mul,add_zero] at h
  constructor
  · obtain ⟨i,a,ha,e⟩ := h.1
    exact ⟨i,e.symm ▸ ha⟩
  · rintro a ⟨i,ha⟩
    exact h.2 ⟨i,a,ha,rfl⟩

lemma candidate_iff (hn : good n) (hd : exactDepth n) (r : Time) (B : ℝ) (x : ℤ) :
    candidate r B (stop r n) x ↔ near r B n x := by
  have hf := flat_max hn hd r
  constructor
  · rintro ⟨cs,hc,h⟩
    obtain ⟨a,ha,hl⟩ := words_bounded hn hc
    obtain ⟨y,hy⟩ := hf.1
    obtain ⟨ds,hds,e⟩ := best_word hn hy
    exact ⟨a,ha,e.trans_le ((h y ds hds).trans (add_le_add_left hl _))⟩
  rintro ⟨a,ha,h⟩
  obtain ⟨cs,hcs,rfl⟩ := best_word hn ha
  refine ⟨cs,hcs,fun y ds hds => ?_⟩
  obtain ⟨q,hq,hl⟩ := words_bounded hn hds
  exact hl.trans ((hf.2 ⟨y,hq⟩).trans h)

def edge (b : Bool) (A : ℤ → Prop) (i : ℤ) : Prop :=
  A i ∧ ∀ j, A j → if b then j ≤ i else i ≤ j

lemma edge_unique {b : Bool} {A : ℤ → Prop} {i j : ℤ} (hi : edge b A i) (hj : edge b A j) :
    i = j := by
  have h := hi.2 j hj.1
  have h' := hj.2 i hi.1
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte] at h h' <;> omega

lemma near_edge (hn : good n) (hd : exactDepth n) (hB : 0 ≤ B) (b : Bool) (r : Time) :
    ∃ i, edge b (near r B n) i := by
  have hf : {i | near r B n i}.Finite := by
    apply (((path_formula hn (marks full) 0 r bot_le 0).1).image fun p => p.2.1).subset
    rintro i ⟨a,ha,_⟩
    obtain ⟨cs,⟨q,hq⟩,_⟩ := ((best_coe hn bot_le).mp ha).1
    exact ⟨(cs,i,q),hq,rfl⟩
  obtain ⟨i,hi⟩ := (flat_max hn hd r).1
  have he : hf.toFinset.Nonempty := ⟨i,hf.mem_toFinset.mpr ⟨_,hi,le_add_of_nonneg_right hB⟩⟩
  cases b
  · exact ⟨_,hf.mem_toFinset.mp (hf.toFinset.min'_mem he),
      fun _ hj => hf.toFinset.min'_le _ (hf.mem_toFinset.mpr hj)⟩
  · exact ⟨_,hf.mem_toFinset.mp (hf.toFinset.max'_mem he),
      fun _ hj => hf.toFinset.le_max' _ (hf.mem_toFinset.mpr hj)⟩

lemma extreme_reader (r : Time) {B : ℝ} (hB : 0 ≤ B) (b : Bool) :
    ∃ f : Counts → ℤ, Measurable f ∧ ∀ n, good n → exactDepth n →
      edge b (near r B n) (f (stop r n)) := by
  let A (i : ℤ) := {n | edge b (candidate r B n) i}
  have hm (i : ℤ) : MeasurableSet (A i) := by
    simp only [A,edge,ofPred_and,ofPred_forall,imp_iff_not_or,ofPred_or]
    exact (candidate_meas r B i).inter (MeasurableSet.iInter fun j =>
      (candidate_meas r B j).compl.union (MeasurableSet.const _))
  obtain ⟨g,hg⟩ := exists_surjective_nat ℤ
  let p (n : Counts) (k : ℕ) := n ∈ A (g k) ∨ n ∉ ⋃ i, A i
  have hp (n : Counts) : ∃ k, p n k := by
    by_cases h : n ∈ ⋃ i, A i
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      obtain ⟨k,rfl⟩ := hg i
      exact ⟨k,.inl hi⟩
    exact ⟨0,.inr h⟩
  have h : Measurable fun n => Nat.find (hp n) :=
    measurable_find hp fun k => (hm (g k)).union (MeasurableSet.iUnion hm).compl
  refine ⟨fun n => g (Nat.find (hp n)),(measurable_of_countable g).comp h,?_⟩
  intro n hn hd
  have he : candidate r B (stop r n) = near r B n :=
    funext fun i => propext (candidate_iff hn hd _ _ i)
  obtain ⟨i,hi⟩ := near_edge hn hd hB b r
  rw [← he] at hi ⊢
  exact (Nat.find_spec (hp (stop r n))).resolve_right fun h' => h' (mem_iUnion.mpr ⟨i,hi⟩)

end TetrominoDeposition.Sh.UprightScales.Control
