/-
Le Chen. I9, L:sh-i9, Chapter 20. Adapted from Sh/InverseScale/Rule.lean for the bar with
move reward 3/4.
-/
module

public import TetrominoDeposition.Sh.AnchorValues
public import TetrominoDeposition.Sh.UprightInverseTarget
public import TetrominoDeposition.Sh.UprightInverse.Meet
public import TetrominoDeposition.Sh.UprightInverse.Flat
public import TetrominoDeposition.Ages.KernelReader
public import TetrominoDeposition.Cell.ReflectInputs
public import TetrominoDeposition.Cell.RestartInputs
public import TetrominoDeposition.Cell.Translations
import TetrominoDeposition.Mix.PathCount
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Upright.Inverse

open Graphical Cell Ages.Diagram Ages.Diagram.Confined

/-! ### The first word with a property -/

lemma first_exists {p : List ℤ → Prop} (h : ∃ v, p v) :
    ∃ w, p w ∧ ∀ v, p v → Encodable.encode w ≤ Encodable.encode v := by
  obtain ⟨w, hw, hm⟩ := (measure (Encodable.encode : List ℤ → ℕ)).wf.has_min {v | p v} h
  exact ⟨w, hw, fun v hv => not_lt.mp (hm v hv)⟩

open Classical in
/-- The first word with property p, in a fixed enumeration of the words. -/
def first (p : List ℤ → Prop) : List ℤ := if h : ∃ v, p v then (first_exists h).choose else []

lemma first_spec {p : List ℤ → Prop} (h : ∃ v, p v) : p (first p) := by
  rw [first, dite_eq_left h]
  exact (first_exists h).choose_spec.1

lemma first_iff {p : List ℤ → Prop} {w : List ℤ} : first p = w ↔
    (p w ∧ ∀ v, p v → Encodable.encode w ≤ Encodable.encode v) ∨ (w = [] ∧ ∀ v, ¬p v) := by
  by_cases h : ∃ v, p v
  · have hs := (first_exists h).choose_spec
    have e : first p = (first_exists h).choose := by rw [first, dite_eq_left h]
    rw [e]
    constructor
    · rintro rfl
      exact .inl hs
    · rintro (⟨hw, hm⟩ | ⟨-, no⟩)
      · exact Encodable.encode_injective (le_antisymm (hs.2 _ hw) (hm _ hs.1))
      · exact (no _ hs.1).elim
  · have h' : ∀ v, ¬p v := not_exists.mp h
    rw [first, dite_eq_right h]
    exact ⟨fun e => .inr ⟨e.symm, h'⟩, fun e => e.elim (fun e => (h' _ e.1).elim) fun e => e.1.symm⟩

/-! ### Words of a slab -/

/-- The clocks as the two streams of launches; the second one is empty. -/
def clock (n : Counts) : ClockField := fun p u => if p.2 then n p.1 u else 0

lemma clock_meas : Measurable clock := by
  refine Measurable.of_eval fun p => Measurable.of_eval fun u => ?_
  unfold clock
  split
  · fun_prop
  · exact measurable_const

/-- The word cs is a path from output zero on (0,t]. -/
def link (t : Time) (n : Counts) (cs : List ℤ) : Prop :=
  ∃ k, word (clock n) t cs 0 (Ioc 0 t) cs.sum k

lemma link_meas (t : Time) (cs : List ℤ) : MeasurableSet {n | link t n cs} :=
  clock_meas (test_exists fun k => word_meas t cs _ _ k (fun _ => Ioc 0 t)
    fun i p => arrive_meas t i p measurableSet_Ioc)

variable {n m : Counts} {a t : Time} {y : ℤ} {cs : List ℤ}

lemma stream_full (hn : regular n) (e : Bool) (i : ℤ) (u : Time) :
    stream e n full i u = if e then n i u else 0 := by
  cases e
  · simp [stream, splitAt, splitCount, full, hits]
  · exact congrFun (congrFun (Mix.stream_all hn) i) u

/-- Counts that agree with a slab of n have the words of that slab. -/
lemma link_iff (hn : regular n) (h : ∀ i u, u ≤ t → m i u = elapsed a n (i + y) u) :
    link t m cs ↔ ∃ q, Route n (marks full) a y (Ioc a (a + t)) cs (y + cs.sum) q := by
  have ht (W : ℝ) : Tracks (clock m) n full a t y W := by
    intro i _ e u hu
    simp only [clock, elapsed, stream_full hn]
    cases e
    · simp
    · simpa [elapsed] using h i u hu
  refine exists_congr fun k => ?_
  have e := word_iff (x := cs.sum) (k := k) hn (ht _) (confined_sum cs 0) Subset.rfl
    (moved_closed a 0 t)
  rwa [add_zero, zero_add, add_comm cs.sum y] at e

lemma link_self (hn : regular n) :
    link t n cs ↔ ∃ q, Route n (marks full) 0 0 (Ioc 0 t) cs cs.sum q := by
  have e := link_iff (cs := cs) (a := 0) (y := 0) (t := t) (m := n) hn fun i u _ => by
    simp [elapsed, (hn i).1]
  simpa only [zero_add] using e

lemma link_slab (hn : regular n) (a t : Time) (y : ℤ) :
    link t (anchorSlab n a t y) = link t (elapsed a (shift y n)) := by
  funext cs
  refine propext (Iff.trans (link_iff hn fun i u hu => ?_) (link_iff hn fun i u _ => rfl).symm)
  simp only [anchorSlab, elapsed, min_eq_left hu]

lemma link_reflect (hn : regular n) (hr : regular (reflectCounts n)) :
    link t (reflectCounts n) cs ↔ link t n (cs.map Neg.neg) := by
  have e : (cs.map Neg.neg).sum = -cs.sum := List.sum_neg cs |>.symm
  have hf : reflectBits full = full := rfl
  rw [link_self hn, link_self hr, e]
  refine exists_congr fun q => ⟨fun h => ?_, fun h => ?_⟩
  · have := reflect_route h
    have e' : reflectCounts (reflectCounts n) = n := by
      funext i
      simp [reflectCounts]
    rw [hf, neg_zero, e'] at this
    exact this
  · have := reflect_route h
    rw [hf, neg_zero, neg_neg, List.map_map] at this
    simpa using this

/-! ### The rule -/

/-- Words within A of the longest one. -/
def near (A : ℝ) (S : List ℤ → Prop) (cs : List ℤ) : Prop :=
  S cs ∧ ∀ ds, S ds → reward (3/4) ds ≤ reward (3/4) cs + A

/-- Among these, a word with the largest or the smallest input. -/
def extreme (A : ℝ) (dir : Bool) (S : List ℤ → Prop) (cs : List ℤ) : Prop :=
  near A S cs ∧ ∀ ds, near A S ds → if dir then ds.sum ≤ cs.sum else cs.sum ≤ ds.sum

def pick (A : ℝ) (t : Time) (dir : Bool) (n : Counts) : List ℤ := first (extreme A dir (link t n))

lemma near_meas (A : ℝ) (t : Time) (cs : List ℤ) : MeasurableSet {n | near A (link t n) cs} :=
  both (link_meas t cs) (test_forall fun ds => test_imp (link_meas t ds) (test_const _))
where
  both {p q : Counts → Prop} (hp : MeasurableSet {n | p n}) (hq : MeasurableSet {n | q n}) :
      MeasurableSet {n | p n ∧ q n} := hp.inter hq

lemma extreme_meas (A : ℝ) (t : Time) (dir : Bool) (cs : List ℤ) :
    MeasurableSet {n | extreme A dir (link t n) cs} :=
  near_meas.both (near_meas A t cs)
    (test_forall fun ds => test_imp (near_meas A t ds) (test_const _))

lemma pick_meas (A : ℝ) (t : Time) (dir : Bool) (w : List ℤ) :
    MeasurableSet {n | pick A t dir n = w} := by
  have h₁ : MeasurableSet {n | extreme A dir (link t n) w ∧ ∀ v, extreme A dir (link t n) v →
      Encodable.encode w ≤ Encodable.encode v} :=
    near_meas.both (extreme_meas A t dir w)
      (test_forall fun v => test_imp (extreme_meas A t dir v) (test_const _))
  have h₂ : MeasurableSet {n | w = [] ∧ ∀ v, ¬extreme A dir (link t n) v} :=
    near_meas.both (test_const _)
      (test_forall (p := fun n v => ¬extreme A dir (link t n) v)
        fun v => (extreme_meas A t dir v).compl)
  convert h₁.union h₂ using 1
  ext n
  exact first_iff

lemma links_finite (hn : good n) (t : Time) : {cs | link t n cs}.Finite := by
  refine (((path_formula hn (marks full) 0 t bot_le 0).1).image Prod.fst).subset fun cs h => ?_
  obtain ⟨q, h⟩ := (link_self hn.1).mp h
  exact ⟨(cs, _, q), h, rfl⟩

lemma link_exists (hn : good n) (t : Time) : ∃ cs, link t n cs ∧ reward (3/4) cs = flat n t 0 := by
  obtain ⟨x, cs, q, h, e⟩ := flat_winner hn t 0
  have hx := ((wordLaw (3/4) (by constructor <;> norm_num)).2 _ _ _ _ _ _ _ _ ⟨⟨q, h⟩, rfl⟩).1
  rw [zero_add] at hx
  exact ⟨cs, (link_self hn.1).mpr ⟨q, hx ▸ h⟩, e⟩

lemma link_pay (hn : good n) (h : link t n cs) : reward (3/4) cs ≤ flat n t 0 := by
  obtain ⟨q, h⟩ := (link_self hn.1).mp h
  exact pay_le_flat hn h

lemma near_iff (hn : good n) {A : ℝ} :
    near A (link t n) cs ↔ link t n cs ∧ flat n t 0 ≤ reward (3/4) cs + A := by
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h ds hd => (link_pay hn hd).trans h⟩
  obtain ⟨ds, hd, e⟩ := link_exists hn t
  exact e ▸ h ds hd

lemma extreme_exists (hn : good n) {A : ℝ} (hA : 0 ≤ A) (t : Time) (dir : Bool) :
    ∃ cs, extreme A dir (link t n) cs := by
  have hf : {cs | near A (link t n) cs}.Finite := (links_finite hn t).subset fun _ h => h.1
  have hne : {cs | near A (link t n) cs}.Nonempty := by
    obtain ⟨cs, h, e⟩ := link_exists hn t
    exact ⟨cs, (near_iff hn).mpr ⟨h, by linarith⟩⟩
  cases dir
  · obtain ⟨cs, h, hm⟩ := hf.exists_minimalFor List.sum _ hne
    exact ⟨cs, h, fun ds hd => (le_total cs.sum ds.sum).elim id fun e => hm hd e⟩
  · obtain ⟨cs, h, hm⟩ := hf.exists_maximalFor List.sum _ hne
    exact ⟨cs, h, fun ds hd => (le_total ds.sum cs.sum).elim id fun e => hm hd e⟩

lemma pick_spec (hn : good n) {A : ℝ} (hA : 0 ≤ A) (t : Time) (dir : Bool) :
    extreme A dir (link t n) (pick A t dir n) := first_spec (extreme_exists hn hA t dir)

/-- The two directions are exchanged by the reflection. -/
lemma pick_reflect (hn : good n) (hr : good (reflectCounts n)) {A : ℝ} (hA : 0 ≤ A) (t : Time) :
    (pick A t false n).sum = -(pick A t true (reflectCounts n)).sum := by
  have hs (l : List ℤ) : (l.map Neg.neg).sum = -l.sum := (List.sum_neg l).symm
  have nn (l : List ℤ) : (l.map Neg.neg).map Neg.neg = l := by simp
  have key (l : List ℤ) :
      near A (link t (reflectCounts n)) l ↔ near A (link t n) (l.map Neg.neg) := by
    constructor
    · rintro ⟨h, hm⟩
      refine ⟨(link_reflect hn.1 hr.1).mp h, fun ds hd => ?_⟩
      have := hm (ds.map Neg.neg) ((link_reflect hn.1 hr.1).mpr (by rwa [nn]))
      simpa only [Anchor.reward_neg] using this
    · rintro ⟨h, hm⟩
      refine ⟨(link_reflect hn.1 hr.1).mpr h, fun ds hd => ?_⟩
      have := hm (ds.map Neg.neg) ((link_reflect hn.1 hr.1).mp hd)
      simpa only [Anchor.reward_neg] using this
  have h₁ := pick_spec hn hA t false
  have h₂ := pick_spec hr hA t true
  have a₁ := h₁.2 _ ((key _).mp h₂.1)
  have a₂ := h₂.2 ((pick A t false n).map Neg.neg) ((key _).mpr (by rw [nn]; exact h₁.1))
  simp only [Bool.false_eq_true, ite_false, ite_true, hs] at a₁ a₂
  omega

/-! ### Laws -/

section Laws

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

lemma square_inputs (h : Clocks P N) :
    Inputs (Measure.dirac (cell true)) P N (fun _ _ => cell true) :=
  ⟨h, measurable_const, indepFun_const_right _ _, fixed_indep _,
    fun _ => ⟨aemeasurable_const, by simp [Measure.map_const]⟩⟩

lemma slab_same (h : Clocks P N) (a : Time) (y : ℤ) :
    IdentDistrib (fun ω => elapsed a (shift y (N ω))) N P P := by
  have hs : Clocks P (fun ω => shift y (N ω)) := (shifted_inputs (square_marks h) y).1
  exact ((cut_inputs (square_inputs hs) a).2.comp measurable_fst).trans (same_clocks hs h)

lemma mirror_clocks (h : Clocks P N) : Clocks P (fun ω => reflectCounts (N ω)) :=
  (reflect_inputs (square_marks h)).1

lemma pick_slab (h : Clocks P N) (A : ℝ) (a t : Time) (y : ℤ) (dir : Bool) :
    ∀ᵐ ω ∂P, pick A t dir (anchorSlab (N ω) a t y) = pick A t dir (elapsed a (shift y (N ω))) := by
  filter_upwards [good_ae h] with ω hn
  rw [pick, link_slab hn.1, pick]

end Laws

end TetrominoDeposition.Sh.Upright.Inverse
