/-
Le Chen. T:sh-order, I10f. Closed time windows on regular counts. Book, Chapters 16 and
20.
-/
module

public import TetrominoDeposition.Sh.UprightLocalProofAssociation
public import TetrominoDeposition.Sh.Anchor.Base

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.LocalBox

open Graphical Shells
open Anchor (Span axis pre post)

open Function
open scoped Topology

variable {n : Counts} {e T u : Time} {J : Set ℤ} {i : ℤ}

/-- Use a zero record off the retained set of sites. -/
def extend (J : Set ℤ) (x : J → Time → ℕ) : Counts :=
  fun i => if h : i ∈ J then x ⟨i,h⟩ else fun _ => 0

lemma extend_meas (J : Set ℤ) : Measurable (extend J) := by
  refine Measurable.of_eval fun i => ?_
  by_cases h : i ∈ J
  · simp only [extend,dite_eq_left h]
    exact measurable_pi_apply _
  · simp only [extend,dite_eq_right h]
    exact measurable_const

def floorCount (e : Time) (x : Time → ℕ) : ℕ := if 0 < e then leftLim x e else 0

def clip (e T : Time) (J : Set ℤ) (n : Counts) : Counts :=
  extend J fun j u => n j.1 (min u T) - floorCount e (n j.1)

lemma clip_in (h : i ∈ J) :
    clip e T J n i = fun s => n i (min s T) - floorCount e (n i) :=
  dite_eq_left h

lemma clip_off (h : i ∉ J) : clip e T J n i = fun _ => 0 :=
  dite_eq_right h

lemma clip_mono (hn : regular n) (i : ℤ) : Monotone (clip e T J n i) := by
  by_cases hi : i ∈ J
  · rw [clip_in hi]
    exact fun _ _ h => Nat.sub_le_sub_right ((hn i).2.1 (min_le_min h le_rfl)) _
  · rw [clip_off hi]
    exact monotone_const

lemma clip_right (hn : regular n) (i : ℤ) :
    ContinuousWithinAt (clip e T J n i) (Ioi u) u := by
  by_cases hi : i ∈ J
  · rw [clip_in hi]
    rcases lt_or_ge u T with h|h
    · simp only [ContinuousWithinAt, min_eq_left h.le]
      refine (((continuous_of_discreteTopology (f := fun k : ℕ => k - floorCount e (n i))).tendsto
        (n i u)).comp ((hn i).2.2.1.isRightContinuous u).tendsto).congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with r hr
      rw [Function.comp_apply,min_eq_left (le_of_lt hr)]
    · simp only [ContinuousWithinAt]
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with r hr
      rw [min_eq_right h,min_eq_right (h.trans (le_of_lt hr))]
  · rw [clip_off hi]
    exact continuousWithinAt_const

lemma clip_left (hn : regular n) (hi : i ∈ J) (hu : 0 < u) :
    leftLim (clip e T J n i) u =
      if u ≤ T then leftLim (n i) u - floorCount e (n i) else clip e T J n i u := by
  have := nhdsLT_neBot_of_exists_lt ⟨0,hu⟩
  rw [clip_in hi]
  split_ifs with h
  · refine leftLim_eq_of_tendsto ((((continuous_of_discreteTopology
      (f := fun k : ℕ => k - floorCount e (n i))).tendsto _).comp
      ((hn i).2.1.tendsto_leftLim u)).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [Function.comp_apply,min_eq_left (show r ≤ T from le_trans (le_of_lt hr) h)]
  · refine leftLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT (lt_of_not_ge h)] with r hr
    rw [min_eq_right hr.1.le,min_eq_right (lt_of_not_ge h).le]

lemma floor_le (hn : regular n) (h : e ≤ u) (i : ℤ) :
    floorCount e (n i) ≤ leftLim (n i) u := by
  unfold floorCount
  split
  · exact (hn i).2.1.leftLim h
  · exact Nat.zero_le _

lemma clip_ring (hn : regular n) :
    ring (clip e T J n) i u ↔ i ∈ J ∧ e ≤ u ∧ u ≤ T ∧ ring n i u := by
  by_cases hi : i ∈ J
  · by_cases hu : 0 < u
    · unfold ring
      rw [clip_left hn hi hu,clip_in hi]
      simp only [hi,hu,true_and]
      by_cases h : u ≤ T
      · rw [ite_eq_left h,min_eq_left h]
        by_cases h' : e ≤ u
        · have := floor_le hn h' i
          simp only [h,h',true_and]
          omega
        · have H : n i u ≤ floorCount e (n i) := by
            rw [floorCount,ite_eq_left (hu.trans (lt_of_not_ge h'))]
            exact (hn i).2.1.le_leftLim (lt_of_not_ge h')
          simp [h',Nat.sub_eq_zero_of_le H]
      · simp [h]
    · simp [ring,hu]
  · rw [ring,clip_off hi]
    simp [hi]

lemma clip_regular (hn : regular n) : regular (clip e T J n) := by
  intro i
  refine ⟨?_,clip_mono hn _,⟨fun _ => clip_right hn i,fun t => ?_⟩,fun r => ?_,?_⟩
  · by_cases hi : i ∈ J
    · simp only [clip_in hi,min_eq_left (show (0 : Time) ≤ T from bot_le),(hn i).1,Nat.zero_sub]
    · rw [clip_off hi]
  · exact ⟨_,(clip_mono hn i).tendsto_leftLim t⟩
  · exact ((hn i).2.2.2.1 r).subset fun t h => ⟨h.1,((clip_ring hn).mp h.2).2.2.2⟩
  intro t ht
  obtain ⟨hi,he,hu,hr⟩ := (clip_ring hn).mp ht
  obtain ⟨h1,h2⟩ := (hn i).2.2.2.2 _ hr
  constructor
  · have := floor_le hn he i
    rw [clip_left hn hi hr.1]
    simp only [clip_in hi,ite_eq_left hu,min_eq_left hu]
    omega
  · intro j hj
    by_cases ht' : j ∈ J
    · rw [clip_left hn ht' hr.1]
      simp only [clip_in ht',ite_eq_left hu,min_eq_left hu,h2 j hj]
    · rw [clip_off ht']
      have := nhdsLT_neBot_of_exists_lt ⟨0,hr.1⟩
      exact (leftLim_eq_of_tendsto tendsto_const_nhds).symm

lemma box_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (hn : Clocks P N) (e : Time) (t : ℝ) (J : Set ℤ) :
    AEMeasurable (boxData e t J ∘ N) P := by
  let r : Ω → J → Time → ℕ := fun ω j s => N ω j.1 (min s (e + t.toNNReal)) - N ω j.1 e
  have hm : Measurable r := Measurable.of_eval fun j => Measurable.of_eval fun s =>
    (measurable_of_countable (fun p : ℕ × ℕ => p.1-p.2)).comp
      (hn.1.eval.eval.prodMk hn.1.eval.eval)
  apply hm.aemeasurable.congr
  filter_upwards [regular_ae hn,ae_all_iff.mpr (fun i => Cell.quiet_at hn i e)] with ω hω hq
  funext j s
  simp only [r,comp_apply,boxData]
  rcases eq_zero_or_pos e with rfl|he
  · simp [(hω j.1).1]
  · rw [ite_eq_left he,Cell.still_left hω he (hq j.1)]

end TetrominoDeposition.Sh.Upright.LocalBox
