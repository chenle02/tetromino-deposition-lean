/-
Le Chen. Countable meeting tests at the exact interval threshold. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.Hypotheses
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

/-- A closed constraint on interval length can be tested by open
intervals with rational left endpoint and approximating lengths. -/
lemma cyl_gap {a T l : ℝ} (hl : 0 < l) (P : ℝ → Prop) :
    (∀ x z : ℝ, a ≤ x → z ≤ a+T → l ≤ z-x → ∃ t ∈ Ioo x z, P t) ↔
      ∃ n : ℕ, ∀ q : ℚ, (q:ℝ) ∈ Icc a (a+T) →
        (q:ℝ)+l-1/(n+1:ℝ) ≤ a+T →
        ∃ t ∈ Ioo (q:ℝ) ((q:ℝ)+l-1/(n+1:ℝ)), P t := by
  constructor
  · intro h
    by_contra! hn
    choose q hq hq' hz using hn
    obtain ⟨x,hx,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq
      (x := fun n => (q n:ℝ)) hq
    have hd : Tendsto (fun n => 1/((φ n:ℝ)+1)) atTop (𝓝 (0:ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    have hw := (ht.add_const l).sub hd
    rw [sub_zero] at hw
    have hu : x+l ≤ a+T := le_of_tendsto hw (Eventually.of_forall fun i => hq' (φ i))
    obtain ⟨t,⟨h₁,h₂⟩,hp⟩ := h x (x+l) hx.1 hu (by linarith)
    obtain ⟨i,hi,hj⟩ := ((ht.eventually (gt_mem_nhds h₁)).and
      (hw.eventually (lt_mem_nhds h₂))).exists
    exact hz (φ i) t ⟨hi,hj⟩ hp
  rintro ⟨n,h⟩ x z hx hz hlen
  obtain ⟨q,h₁,h₂⟩ := exists_rat_btwn (show x < min z (x+1/((n:ℝ)+1)) by
    exact lt_min (by linarith) (lt_add_of_pos_right _ (by positivity)))
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp h₂
  have hd : (q:ℝ)+l-1/((n:ℝ)+1) ≤ z := by linarith
  obtain ⟨t,⟨ht,hv⟩,hp⟩ := h q ⟨hx.trans h₁.le,h₃.le.trans hz⟩ (hd.trans hz)
  exact ⟨t,⟨h₁.trans ht,hv.trans_le hd⟩,hp⟩

lemma cyl_meet_test {a T l : ℝ} {p q : History} (hl : 0 < l) :
    MeetIn a T l p q ↔
      ∃ n : ℕ, ∀ r : ℚ, (r:ℝ) ∈ Icc a (a+T) →
        (r:ℝ)+l-1/(n+1:ℝ) ≤ a+T →
        ∃ c, time c ∈ Ioo (r:ℝ) ((r:ℝ)+l-1/(n+1:ℝ)) ∧ p.MeetsAt q none c := by
  let P (t : ℝ) := ∃ c, time c = t ∧ p.MeetsAt q none c
  have he (x z : ℝ) :
      (∃ t ∈ Ioo x z, P t) ↔ ∃ c, time c ∈ Ioo x z ∧ p.MeetsAt q none c := by
    constructor
    · rintro ⟨_,ht,c,rfl,hc⟩
      exact ⟨c,ht,hc⟩
    rintro ⟨c,ht,hc⟩
    exact ⟨_,ht,c,rfl,hc⟩
  simpa only [he,MeetIn] using cyl_gap (a := a) (T := T) hl P

end TetrominoDeposition.Shells.Interior
