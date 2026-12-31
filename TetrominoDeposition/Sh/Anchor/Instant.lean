/- Le Chen. Paths of duration zero and their exact square payment. -/
module

public import TetrominoDeposition.Sh.Anchor.Base
public import TetrominoDeposition.Cell.Rule

@[expose] public section
noncomputable section

open MeasureTheory Set Function
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Anchor
open Graphical Shells CuttingPlanarity

variable {n m : Counts} {a b c : Layer} {p q : History}

variable {t : Time} {i j : ℤ}

lemma span_instant (t : Time) : Span (pre t) (post t) :=
  ⟨pre_layer _ _,post_layer _ _,pre_le_post t,post_zero t⟩

lemma one_time {u : Time} (h : pre t ≤ pre u) (k : post u ≤ post t) : u = t := by
  have h₁ : -(t : ℝ) ≤ -(u : ℝ) := Prod.Lex.monotone_fst _ _ h
  have h₂ : -(u : ℝ) ≤ -(t : ℝ) := Prod.Lex.monotone_fst _ _ k
  exact NNReal.coe_injective (neg_injective (le_antisymm h₂ h₁))

private lemma action (hn : regular n) (hp : path n (pre t) (post t) p)
    {d : Decision} (hd : d ∈ p.steps) :
    ring n p.start t ∧ d.post = post t ∧ d.tag = some (p.start,true) ∧ |d.move| ≤ 1 := by
  obtain ⟨u,h₁,h₂,hr,he,hz⟩ := step_info hn (span_instant t) hp hd
  obtain rfl := one_time h₁ h₂
  have h := (hp.1.2.2.2.2.1 d hd).1
  have hs : p.site (pre u) = p.start := hp.2.1 ▸ site_initial hp.1
  rw [hs] at hr hz
  refine ⟨hr,he,hz,?_⟩
  simp [Decision.Allowed,hz,(Cell.cell_data true).2.1] at h
  rw [abs_le]
  omega

lemma instant_only (hn : regular n) (hp : path n (pre t) (post t) p) :
    if ring n p.start t then |p.finish - p.start| ≤ 1 ∧ pay p = 1
    else p.finish = p.start ∧ pay p = 0 := by
  have h := hp.1.2.2.2.1
  have hfin := finish_delta hp.1
  cases he : p.steps with
  | nil =>
    have hnring : ¬ring n p.start t := by
      intro hr
      have hs : p.site (pre t) = p.start := hp.2.1 ▸ site_initial hp.1
      obtain ⟨d,hd,_⟩ := hp.1.2.2.2.2.2 (pre t) (post t) (some (p.start,true))
        hp.2.1.le hp.2.2.symm.le (by rw [hs]; exact (required hn (post_zero t)).mpr ⟨t,hr,rfl,rfl,rfl⟩)
      simp [he] at hd
    simp [hnring,hfin,he,CuttingPlanarity.delta,pay]
  | cons d l =>
    have hd : d ∈ p.steps := he.symm ▸ List.mem_cons_self
    obtain ⟨hr,hp',_,hm⟩ := action hn hp hd
    have hl : l = [] := by
      rw [he] at h
      refine List.eq_nil_iff_forall_not_mem.mpr fun e he' => ?_
      have hx := (List.pairwise_cons.mp h).1 e he'
      have hy := (action hn hp (show e ∈ p.steps by rw [he]; exact List.mem_cons_of_mem d he')).2.1
      exact hx.ne (hp'.trans hy.symm)
    simp [hr,hfin,he,hl,CuttingPlanarity.delta,pay,hm]

private lemma instant_due (hn : regular n) {x y : Layer} {z : Option Cell.Tag}
    (hx : pre t ≤ x) (hy : y ≤ post t) (h : Required (axis n) none i x y z) :
    ring n i t ∧ x = pre t ∧ y = post t ∧ z = some (i,true) := by
  obtain ⟨u,hr,rfl,rfl,rfl⟩ := (required hn (hy.trans (post_zero t))).mp h
  obtain rfl := one_time hx hy
  exact ⟨hr,rfl,rfl,rfl⟩

lemma empty_path (hn : regular n) (h : ¬ring n i t) :
    path n (pre t) (post t) ⟨pre t,post t,i,[]⟩ := by
  refine ⟨⟨pre_layer _ _,post_layer _ _,pre_le_post t,by simp,by simp,?_⟩,rfl,rfl⟩
  intro x y z hx hy hr
  exact (h (instant_due hn hx hy hr).1).elim

lemma step_path (hn : regular n) (h : ring n i t) (k : ℤ) (hk : |k| ≤ 1) :
    path n (pre t) (post t) ⟨pre t,post t,i,[⟨post t,some (i,true),k⟩]⟩ := by
  let d : Decision := ⟨post t,some (i,true),k⟩
  let w : History := ⟨pre t,post t,i,[d]⟩
  have hw : w.site (pre t) = i := by
    rw [site_delta (by simp [w,Ordered])]
    have ne : ¬ post t ≤ pre t := (pre_lt_post _).not_ge
    simp [w,d,past,CuttingPlanarity.delta,ne]
  refine ⟨⟨pre_layer _ _,post_layer _ _,pre_le_post t,by simp,?_,?_⟩,rfl,rfl⟩
  · intro e he
    obtain rfl : e = d := List.mem_singleton.mp he
    refine ⟨?_,le_rfl,pre t,le_rfl,?_⟩
    · change k ∈ readers (Cell.cell true)
      simp [(Cell.cell_data true).2.1]
      rw [abs_le] at hk
      omega
    · exact (required hn (post_zero t)).mpr ⟨t,hw.symm ▸ h,rfl,rfl,by rw [show w.site (pre t) = i from hw]⟩
  · intro x y z hx hy hr
    obtain ⟨_,rfl,rfl,rfl⟩ := instant_due hn hx hy hr
    exact ⟨d, List.mem_singleton_self _, rfl, congrArg (fun j => some (j,true)) hw.symm⟩

lemma instant (hn : regular n) (t : Time) (i : ℤ) :
    {w | ∃ p, path n (pre t) (post t) p ∧ p.start = i ∧ w = (p.finish, pay p)} =
      if ring n i t then {w : ℤ × ℝ | |w.1 - i| ≤ 1 ∧ w.2 = 1} else {(i, 0)} := by
  ext ⟨j,v⟩
  constructor
  · rintro ⟨p,hp,rfl,he⟩
    rw [he]
    have h := instant_only hn hp
    split at h
    next hr => rw [ite_eq_left hr]; exact h
    next hr => rw [ite_eq_right hr]; exact Prod.ext h.1 h.2
  · split
    next hr =>
      rintro ⟨hj,hv⟩
      change |j-i| ≤ 1 at hj
      change v = 1 at hv
      have hp := step_path hn hr _ hj
      refine ⟨_,hp,rfl,?_⟩
      rw [finish_delta hp.1]
      simp [CuttingPlanarity.delta,pay,hv]
    next hr =>
      intro he
      exact ⟨_,empty_path hn hr,rfl,he.trans (by simp [pay,History.finish,History.site,History.word,Cell.tracedSites])⟩

end TetrominoDeposition.Sh.Anchor
