/-
Le Chen. T:sh-order, I13 R3. L:sh-i13. Replacing the middle. Adapted from
Sh.Refill.Splice (SQ2). Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofExterior

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill.Box
open Graphical Shells Anchor Exchange Cuts CuttingPlanarity
open Shells.Variables (Scales radius)
universe u v

variable {m : Counts} {p q u : History} {a b c d : Layer}

lemma pay_append (p q : History) : pay (p.join q) = pay p + pay q := by
  simp [Upright.pay,Bar.historyReward,History.join,add_div]

lemma pay_cut (hp : path m a b p) (hc : p.On none c) :
    pay p = pay (p.restrict a c) + pay (p.restrict c b) := by
  have h := (cutting (axis m)).2.1 p none hp.1 c hc
  rw [hp.2.1,hp.2.2] at h
  exact (congrArg Upright.pay h).symm.trans (pay_append _ _)

lemma restrict_twice (hp : p.Valid (axis m) none) (ha : a ≤ b) (hb : b ≤ c) (hc : c ≤ d) :
    (p.restrict a d).restrict b c = p.restrict b c := by
  have he := site_piece hp.2.2.2.1 (show b ∈ Icc a d from ⟨ha,hb.trans hc⟩)
  unfold History.restrict at *
  simp only [he,List.filter_filter,History.mk.injEq,true_and]
  apply List.filter_congr
  intro x _
  rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true,decide_eq_true_eq]
  grind

lemma cuts_join (hp : path m a b p) (hq : path m b c q) (he : p.finish = q.start) :
    (p.join q).restrict a b = p ∧ (p.join q).restrict b c = q := by
  obtain ⟨_,_,hl,hr⟩ := glue hp hq he
  have h₁ : a ≤ b := hp.2.1.symm.trans_le (hp.1.2.2.1.trans_eq hp.2.2)
  have hs : (p.join q).site a = p.start :=
    (hl a h₁).trans ((congrArg p.site hp.2.1.symm).trans (site_initial hp.1))
  have ht : (p.join q).site b = q.start :=
    (hr b le_rfl).trans ((congrArg q.site hq.2.1.symm).trans (site_initial hq.1))
  have hb (x : Decision) (hx : x ∈ p.steps) : a < x.post ∧ x.post ≤ b := by
    rw [← hp.2.1,← hp.2.2]; exact step_bounds hp.1 hx
  have hc (x : Decision) (hx : x ∈ q.steps) : b < x.post ∧ x.post ≤ c := by
    rw [← hq.2.1,← hq.2.2]; exact step_bounds hq.1 hx
  constructor
  · unfold History.restrict
    rw [hs]
    simp only [History.join,List.filter_append]
    rw [List.filter_eq_self.mpr (fun x hx => decide_eq_true (hb x hx)),
      List.filter_eq_nil_iff.mpr (fun x hx => by
        simp only [decide_eq_true_eq]; exact fun h => (hc x hx).1.not_ge h.2),List.append_nil]
    rw [← hp.2.1,← hp.2.2]
  · unfold History.restrict
    rw [ht]
    simp only [History.join,List.filter_append]
    rw [List.filter_eq_nil_iff.mpr (fun x hx => by
        simp only [decide_eq_true_eq]; exact fun h => (hb x hx).2.not_gt h.1),
      List.filter_eq_self.mpr (fun x hx => decide_eq_true (hc x hx)),List.nil_append]
    rw [← hq.2.1,← hq.2.2]

lemma splice (hp : path m a b p) (hu : path m b c u) (hq : path m c d q)
    (hl : p.finish = u.start) (hr : u.finish = q.start) (v : ℝ) :
    ∃ f, path m a d f ∧ f.start = p.start ∧ f.restrict a b = p ∧
      f.restrict b c = u ∧ f.restrict c d = q ∧
      cost v f = cost v p + cost v u + cost v q := by
  obtain ⟨hx,he,_⟩ := glue hp hu hl
  have hy := (glue hx hq (he.trans hr)).1
  obtain ⟨h₁,h₂⟩ := cuts_join hx hq (he.trans hr)
  have hab := hp.2.1.symm.trans_le (hp.1.2.2.1.trans_eq hp.2.2)
  have hbc := hu.2.1.symm.trans_le (hu.1.2.2.1.trans_eq hu.2.2)
  have hcd := hq.2.1.symm.trans_le (hq.1.2.2.1.trans_eq hq.2.2)
  refine ⟨_,hy,rfl,?_,?_,h₂,?_⟩
  · rw [← restrict_twice hy.1 le_rfl hab hbc,h₁]
    exact (cuts_join hp hu hl).1
  · rw [← restrict_twice hy.1 hab hbc le_rfl,h₁]
    exact (cuts_join hp hu hl).2
  · unfold cost History.duration
    rw [pay_append,pay_append,hy.2.1,hy.2.2,hp.2.1,hp.2.2,hu.2.1,hu.2.2,hq.2.1,hq.2.2]
    ring

lemma cost_split (hp : path m a d p) (hb : IsLayer none b) (hc : IsLayer none c)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (v : ℝ) :
    cost v p = cost v (p.restrict a b) + cost v (p.restrict b c) + cost v (p.restrict c d) := by
  have h := (cut_path hp hb ⟨hab,hbc.trans hcd⟩).2.1
  have he := pay_cut h (on_path h hc ⟨hbc,hcd⟩)
  rw [restrict_twice hp.1 le_rfl hbc hcd,restrict_twice hp.1 hbc hcd le_rfl] at he
  unfold cost History.duration
  rw [pay_cut hp (on_path hp hb ⟨hab,hbc.trans hcd⟩),he,hp.2.1,hp.2.2]
  simp only [History.restrict]
  ring

end TetrominoDeposition.Sh.Upright.Refill.Box
