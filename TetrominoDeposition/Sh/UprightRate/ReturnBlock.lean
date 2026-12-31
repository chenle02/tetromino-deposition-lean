/-
Le Chen. I5, Chapter 20. Port of SQ1 Q6f, Chapter 20. One local block and its mirror.
Adapted from Cell.PowerReturnBlock and PowerReturnMove.
-/
module

public import TetrominoDeposition.Sh.UprightConnection.Grid
public import TetrominoDeposition.Sh.UprightRate.ReturnWeight
public import TetrominoDeposition.Cell.PowerReturnClosure
public import TetrominoDeposition.Cell.TwoProfiles.Search.Routes

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.Gain

open Graphical
open Cell (Window initialWindow moveWindow)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

open Cell
open Shells CuttingPlanarity BarTest
open Anchor (pre post axis Span span_pre used step_info)
open Function
open scoped Classical

namespace Return

variable {I : ℝ → ℝ}

open Cell.SpatialTest
open Cell.Return (blockBox sitesOf chain_resume chain_translate field_law)

variable {n : Counts} {s t : Time} {x y : ℤ} {z k : ℕ}

/-- On the restricted word require a shallow search and a sufficiently
high score from the specified input. -/
def blockTest (s t : Time) (y x : ℤ) (z k : ℕ) : Set ClockField :=
  (BarTest.Link.miss (blockBox s t y k) s t x y (k+1) ((z:ℝ)/4))ᶜ

lemma blockTest_local (s t : Time) (y x : ℤ) (z k : ℕ) :
    IsLocal (blockBox s t y k) (blockTest s t y x z k) := by
  obtain ⟨D,hD,e⟩ := BarTest.Link.miss_local
    (A := blockBox s t y k) (a := s) (b := t) (x := x) (y := y) (k := k+1) (u := (z:ℝ)/4)
  exact ⟨Dᶜ,hD.compl,by rw [blockTest,e]; rfl⟩

def hasWord (n : Counts) (s t : Time) (y x : ℤ) (z : ℕ) :=
  ∃ cs q, Route n (marks full) s y (Ioc s t) cs x q ∧ (z:ℝ)/4 ≤ reward (3/4) cs

lemma blockTest_iff (hn : good n) (hst : s ≤ t) :
    fieldOf n full ∈ blockTest s t y x z k ↔
      hasWord n s t y x z ∧ ¬chain n s (k+1) y (Ioc s t) := by
  rw [blockTest,mem_compl_iff,BarTest.Link.miss_iff (A := blockBox s t y k) (y := y) (k := k+1)
    hn hst
    (fun _ hi _ hu => ⟨hi,hu⟩),not_or,not_not,and_comm]
  refine and_congr_left fun _ => ?_
  constructor
  · rintro ⟨p,hp,hy,hx,hz⟩
    obtain ⟨⟨q,hr⟩,hv⟩ := (PathProof.moves_iff hn hst).mpr ⟨p,hp,hy,hx,rfl,rfl⟩
    exact ⟨p.word,q,hr,hz.trans_eq hv⟩
  · rintro ⟨cs,q,hr,hz⟩
    obtain ⟨p,hp,hy,hx,_,hv⟩ := (PathProof.moves_iff hn hst).mp
      (show moves (3/4) n full s y (Ioc s t) cs x (reward (3/4) cs) from ⟨⟨q,hr⟩,rfl⟩)
    exact ⟨p,hp,hy,hx,hz.trans_eq hv.symm⟩

lemma word_shift (d : ℤ) :
    hasWord (shift d n) s t y x z ↔ hasWord n s t (y+d) (x+d) z := by
  constructor
  · rintro ⟨cs,q,hr,hz⟩
    change Route (shift d n) (shiftMarks d (marks full)) s y _ cs x q at hr
    have r := TwoProfiles.route_shift hr (-d)
    rw [TwoProfiles.shift_shift_counts,TwoProfiles.shift_shift_marks,sub_neg_eq_add,
      sub_neg_eq_add] at r
    exact ⟨cs,q,r,hz⟩
  · rintro ⟨cs,q,hr,hz⟩
    have r := TwoProfiles.route_shift hr d
    rw [add_sub_cancel_right,add_sub_cancel_right] at r
    exact ⟨cs,q,r,hz⟩

lemma word_resume (hn : good n) (a m : Time) :
    (hasWord (elapsed a n) 0 m y x z ∧ ¬chain (elapsed a n) 0 (k+1) y (Ioc 0 m)) ↔
    (hasWord n a (a+m) y x z ∧ ¬chain n a (k+1) y (Ioc a (a+m))) := by
  have hw : moved a (Ioc 0 m) (Ioc a (a+m)) := by
    simpa only [add_zero] using moved_closed a 0 m
  refine and_congr ?_ (not_congr ⟨fun h => ?_,fun h => ?_⟩)
  · refine exists_congr fun cs => exists_congr fun q => and_congr_left fun _ => ?_
    have h := (resume_routes hn a (marks full)).2 (initialWindow m) y cs x q
    simp only [initialWindow,add_zero] at h
    exact h
  · simpa only [add_zero] using elapsed_chain hn.1 hw h
  · exact chain_resume hn.1 hw (by simpa only [add_zero] using h)

/-- The block from y to x read on the reflected clocks. -/
def mirrorTest (s t : Time) (y x : ℤ) (z k : ℕ) : Set ClockField :=
  Cell.Return.mirror ⁻¹' blockTest s t (-y) (-x) z k

lemma mirrorTest_local (s t : Time) (y x : ℤ) (z k : ℕ) :
    IsLocal (blockBox s t y k) (mirrorTest s t y x z k) := by
  obtain ⟨D,hD,e⟩ := blockTest_local s t (-y) (-x) z k
  let f : (Observation → ℕ) → Observation → ℕ := fun u o => u ((-o.1.1,o.1.2),o.2)
  have hf : Measurable f := Measurable.of_eval fun o => measurable_pi_apply _
  refine ⟨f ⁻¹' D,hf hD,?_⟩
  rw [mirrorTest, e, ← preimage_comp, ← preimage_comp]
  congr 1
  funext φ o
  obtain ⟨⟨i,c⟩,a,b⟩ := o
  have hA : blockBox s t (-y) k (i,c) = blockBox s t y k (-i,c) := by
    ext v
    simp only [blockBox, sitesOf, Finset.mem_Icc, mem_ofPred_eq]
    refine and_congr_left fun _ => ?_
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  by_cases h : a ≤ b ∧ Ioc a b ⊆ blockBox s t y k (-i,c)
  · have h' : a ≤ b ∧ Ioc a b ⊆ blockBox s t (-y) k (i,c) := by rw [hA]; exact h
    simp only [comp_apply, region, f, Cell.Return.mirror, h, h', and_self, ite_true]
  · have h' : ¬ (a ≤ b ∧ Ioc a b ⊆ blockBox s t (-y) k (i,c)) := by rw [hA]; exact h
    simp only [comp_apply, region, f, Cell.Return.mirror, h, h', ite_false]

lemma of_word (hn : good n) (hst : s ≤ t) {cs : List ℤ} {q : ℤ}
    (hr : Route n (marks full) s y (Ioc s t) cs x q) (hz : (z:ℝ)/4 ≤ reward (3/4) cs)
    (hk : cs.length ≤ k) :
    ∃ p, path n (pre t) (pre s) p ∧ p.start = y ∧ p.finish = x ∧
      (z:ℝ)/4 ≤ pay p ∧ (p.steps.length : ℝ) ≤ k := by
  obtain ⟨p,hp,hy,hx,hw,hv⟩ := (PathProof.moves_iff hn hst).mp
    (show moves (3/4) n full s y (Ioc s t) cs x (reward (3/4) cs) from ⟨⟨q,hr⟩,rfl⟩)
  have hl : p.steps.length = cs.length := by rw [← hw,History.word,List.length_map]
  exact ⟨p,hp,hy,hx,hz.trans_eq hv.symm,by rw [hl]; exact_mod_cast hk⟩

/-- Reflection keeps the stays of a word and hence its reward. -/
lemma reward_neg (cs : List ℤ) : reward (3/4) (cs.map Neg.neg) = reward (3/4) cs := by
  have h : (cs.map Neg.neg).count 0 = cs.count 0 := by
    induction cs with
    | nil => rfl
    | cons c cs ih => simp only [List.map_cons,List.count_cons,ih,beq_iff_eq,neg_eq_zero]
  rw [reward,reward,h,List.length_map]

lemma block_path (hn : good n) (hst : s ≤ t) (h : fieldOf n full ∈ blockTest s t y x z k) :
    ∃ p, path n (pre t) (pre s) p ∧ p.start = y ∧ p.finish = x ∧
      (z:ℝ)/4 ≤ pay p ∧ (p.steps.length : ℝ) ≤ k := by
  obtain ⟨⟨cs,q,hr,hz⟩,hd⟩ := (blockTest_iff hn hst).mp h
  exact of_word hn hst hr hz (Nat.le_of_lt_succ (AnchorTest.short_route hr hd))

lemma mirror_path (hn : good n) (hg : good (reflectCounts n)) (hst : s ≤ t)
    (h : fieldOf n full ∈ mirrorTest s t y x z k) :
    ∃ p, path n (pre t) (pre s) p ∧ p.start = y ∧ p.finish = x ∧
      (z:ℝ)/4 ≤ pay p ∧ (p.steps.length : ℝ) ≤ k := by
  have h' : fieldOf (reflectCounts n) full ∈ blockTest s t (-y) (-x) z k := h
  obtain ⟨⟨cs,q,hr,hz⟩,hd⟩ := (blockTest_iff hg hst).mp h'
  have r := reflect_route hr
  rw [reflectCounts_twice,neg_neg,neg_neg] at r
  change Route n (marks full) s y _ (cs.map Neg.neg) x q at r
  exact of_word hn hst r (hz.trans_eq (reward_neg cs).symm)
    (by simpa using Nat.le_of_lt_succ (AnchorTest.short_route hr hd))

end Return

end TetrominoDeposition.Sh.Upright.Gain
