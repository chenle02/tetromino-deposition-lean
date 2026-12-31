/-
Le Chen. I5. Book, Chapter 20. Adapted from SQ1 Q7, Sh/Contacts/ Affected, Portion, Wait.
-/
module

public import TetrominoDeposition.Sh.UprightContacts.Core.KeyDisjoint
public import TetrominoDeposition.Sh.UprightContacts.LocalTests
public import TetrominoDeposition.Sh.UprightContacts.Core.ShortClock

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

section
open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical

open Shells
open Anchor (pre post used)
open BarTest (band)

/-- Only launches in the physical half-open box may change. -/
def Change (n m : Counts) (u v : Time) (i : ℤ) (w : ℝ) : Prop :=
  ∀ (r : Time) (x : ℤ), ¬(ring n x r ↔ ring m x r) → r ∈ Ioc u v ∧ x ∈ band i w

variable {n m : Counts} {u v t s : Time} {p : History} {i : ℤ} {w : ℝ}

lemma Change.symm (h : Change n m u v i w) : Change m n u v i w :=
  fun r x hne => h r x (fun he => hne he.symm)

def affected (n m : Counts) (t s : Time) (p : History) : Set Time :=
  {r | pre t ≤ pre r ∧ post r ≤ pre s ∧
    ¬(ring n (p.site (pre r)) r ↔ ring m (p.site (pre r)) r)}

lemma band_finite (i : ℤ) (w : ℝ) : (band i w).Finite := by
  refine (finite_Icc ⌈(i : ℝ) - w⌉ ⌊(i : ℝ) + w⌋).subset ?_
  intro j hj
  obtain ⟨hl,hr⟩ := abs_le.mp (show |(j : ℝ) - i| ≤ w from hj)
  exact ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩

lemma Change.finite (h : Change n m u v i w) (hn : regular n) (hm : regular m)
    (t s : Time) (p : History) : (affected n m t s p).Finite := by
  have hs : (⋃ x ∈ band i w, {r | r ≤ v ∧ ring n x r} ∪ {r | r ≤ v ∧ ring m x r}).Finite :=
    (band_finite i w).biUnion fun x _ => ((hn x).2.2.2.1 v).union ((hm x).2.2.2.1 v)
  refine hs.subset ?_
  intro r hr
  obtain ⟨hrv,hband⟩ := h _ _ hr.2.2
  refine mem_iUnion₂.mpr ⟨_,hband,?_⟩
  by_cases he : ring n (p.site (pre r)) r
  · exact .inl ⟨hrv.2,he⟩
  · exact .inr ⟨hrv.2,Classical.byContradiction fun h' => hr.2.2 (iff_of_false he h')⟩

lemma post_le_pre {x y : Time} (h : post x ≤ pre y) : y < x := by
  have h' : -(x : ℝ) ≤ -(y : ℝ) := Prod.Lex.monotone_fst _ _ h
  exact lt_of_le_of_ne (NNReal.coe_le_coe.mp (neg_le_neg_iff.mp h')) (fun e => by
    subst y
    exact (CuttingPlanarity.pre_lt_post _).not_ge h)

lemma pre_lt_post_of_le {x y : Time} (h : y ≤ x) : pre x < post y :=
  lt_of_le_of_lt (Anchor.span_pre h).2.2.1 (CuttingPlanarity.pre_lt_post _)

lemma Change.transfer_before (hn : regular n) (hm : regular m)
    (hp : path n (pre t) (pre s) p) {r : Time} (hl : IsGreatest (affected n m t s p) r) :
    path m (pre t) (pre r) (p.restrict (pre t) (pre r)) := by
  have hrt : -(t : ℝ) ≤ -(r : ℝ) := Prod.Lex.monotone_fst _ _ hl.1.1
  have I : pre r ∈ Icc (pre t) (pre s) :=
    ⟨hl.1.1,(Anchor.pre_le_post _).trans hl.1.2.1⟩
  refine Anchor.transfer hn hm (Anchor.span_pre (NNReal.coe_le_coe.mp (neg_le_neg_iff.mp hrt)))
    (Anchor.cut_path hp (.inl rfl) I).1 ?_
  intro z hz hz'
  rw [CuttingPlanarity.site_piece hp.1.2.2.2.1 ⟨hz,(Anchor.pre_le_post _).trans hz'⟩]
  exact Classical.byContradiction fun he => (post_le_pre hz').not_ge (hl.2 ⟨hz,hz'.trans I.2,he⟩)

lemma Change.transfer_after (hn : regular n) (hm : regular m)
    (hp : path n (pre t) (pre s) p) {r : Time} (hl : IsLeast (affected n m t s p) r) :
    path m (post r) (pre s) (p.restrict (post r) (pre s)) := by
  have I : post r ∈ Icc (pre t) (pre s) :=
    ⟨hl.1.1.trans (Anchor.pre_le_post _),hl.1.2.1⟩
  have J : Anchor.Span (post r) (pre s) :=
    ⟨.inr (.inl rfl),.inl rfl,I.2,(Anchor.pre_le_post s).trans (Anchor.post_zero s)⟩
  refine Anchor.transfer hn hm J (Anchor.cut_path hp J.1 I).2.1 ?_
  intro z hz hz'
  rw [CuttingPlanarity.site_piece hp.1.2.2.2.1 ⟨hz,(Anchor.pre_le_post _).trans hz'⟩]
  exact Classical.byContradiction fun he => (post_le_pre hz).not_ge (hl.2 ⟨I.1.trans hz,hz',he⟩)

end TetrominoDeposition.Sh.Upright.IntegerContacts

end

section
open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical

open Shells
open Anchor (pre post used)
open BarTest (band)

variable {n m : Counts} {u v t s : Time} {p : History} {i : ℤ} {w : ℝ}

lemma used_sub {e f : History} (h : ∀ d ∈ e.steps, d ∈ f.steps) (n : Counts) :
    used n e ⊆ used n f := by
  intro k hk
  obtain ⟨d,hd,he⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hk)
  exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨d,h d hd,he⟩)

/-- The outer portions are valid in the comparison record. The inner portion
uses only keys of the original prefix and its last launch may be a jump. -/
structure Portion (n m : Counts) (u v t s : Time) (i : ℤ) (w : ℝ) (p : History) where
  x : Time
  y : Time
  du : u < y
  dv : x ≤ v
  xy : y ≤ x
  left : History
  middle : History
  right : History
  lpath : path m (pre t) (pre x) left
  inner : path n (pre x) (post y) middle
  rpath : path m (post y) (pre s) right
  beg : left.start = p.start
  mid : left.finish = middle.start
  last : middle.finish = right.start
  fin : right.finish = p.finish
  small : middle.start ∈ band i w
  close : middle.finish ∈ band i (w+1)
  keys : used n middle ⊆ used n p
  sum : pay p = pay left + pay middle + pay right

lemma end_band (hn : regular n) (h : path n (pre t) (pre s) p)
    {y : Time} (hy : y ∈ affected n m t s p)
    (hb : p.site (pre y) ∈ band i w) : p.site (post y) ∈ band i (w+1) := by
  have ly := Anchor.span_instant y
  obtain ⟨_,hr,_,_,_⟩ := Anchor.cut_path h ly.1
    ⟨hy.1,(Anchor.pre_le_post _).trans hy.2.1⟩
  obtain ⟨hl,_,he,hs, _⟩ := Anchor.cut_path hr ly.2.1 ⟨ly.2.2.1,hy.2.1⟩
  rw [CuttingPlanarity.site_piece h.1.2.2.2.1 ⟨ly.2.2.1,hy.2.1⟩] at he
  have H := Anchor.instant_only hn hl
  have hstep : |p.site (post y) - p.site (pre y)| ≤ 1 := by
    rw [← he, show p.site (pre y) = _ from hs.symm]
    split at H
    · exact H.1
    · rw [H.1]; simp
  have hs : |(p.site (post y) : ℝ) - p.site (pre y)| ≤ 1 := by exact_mod_cast hstep
  exact (abs_sub_le _ (p.site (pre y) : ℝ) _).trans ((add_le_add hs hb).trans_eq (add_comm _ _))

lemma Change.portion (hmn : Change n m u v i w) (hn : regular n) (hm : regular m)
    (hst : s ≤ t) (h : path n (pre t) (pre s) p) :
    path m (pre t) (pre s) p ∨ Nonempty (Portion n m u v t s i w p) := by
  by_cases H : (affected n m t s p).Nonempty
  · have hfin := (hmn.finite hn hm t s p).isCompact
    obtain ⟨x,hx⟩ := hfin.exists_isGreatest H
    obtain ⟨y,hy⟩ := hfin.exists_isLeast H
    obtain ⟨dx,bx⟩ := hmn _ _ hx.1.2.2
    obtain ⟨dy,by'⟩ := hmn _ _ hy.1.2.2
    have hxy : y ≤ x := hx.2 hy.1
    have I : post y ∈ Icc (pre t) (pre s) :=
      ⟨hy.1.1.trans (Anchor.pre_le_post _),hy.1.2.1⟩
    have J : pre x ∈ Icc (pre t) (post y) := ⟨hx.1.1,(pre_lt_post_of_le hxy).le⟩
    have ly := (Anchor.span_instant y).2.1
    have lx := (Anchor.span_instant x).1
    obtain ⟨ha,_,hu,hw,hf⟩ := Anchor.cut_path h ly I
    obtain ⟨_,hb,_,_,hf'⟩ := Anchor.cut_path ha lx J
    have eq := CuttingPlanarity.site_piece h.1.2.2.2.1 J
    have Ia : pre x ∈ Icc (pre t) (pre s) := ⟨J.1,J.2.trans I.2⟩
    obtain ⟨_,_,hd,hs,_⟩ := Anchor.cut_path h lx Ia
    refine .inr ⟨⟨x,y,dy.1,dx.2,hxy,_,_,_,Change.transfer_before hn hm h hx,
      hb,Change.transfer_after hn hm h hy,hs,hd.trans eq.symm,hf'.trans hu,hf,?_,?_,?_,?_⟩⟩
    · change (p.restrict (pre t) (post y)).site (pre x) ∈ band i w
      rw [eq]; exact bx
    · rw [hf',hu]
      exact end_band hn h hy.1 by'
    · exact used_sub (fun d hd' => (List.mem_filter.mp (List.mem_filter.mp hd').1).1) _
    · rw [PathProof.pay_split h (Anchor.on_path h ly I),
        PathProof.pay_split ha (Anchor.on_path ha lx J)]
      have l : (p.restrict (pre t) (post y)).restrict (pre t) (pre x) =
          p.restrict (pre t) (pre x) := by
        unfold History.restrict
        simp only [List.filter_filter]
        congr 1
        apply List.filter_congr
        intro d _
        rw [Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨fun h' => h'.1,fun h' => ⟨h',h'.1,h'.2.trans J.2⟩⟩
      rw [l]
  · exact .inl (Anchor.transfer hn hm (Anchor.span_pre hst) h fun r h1 h2 =>
      Classical.byContradiction fun he => H ⟨r,h1,h2,he⟩)

end TetrominoDeposition.Sh.Upright.IntegerContacts

end

section
open Set

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical Shells
open Anchor (pre post)
open BarTest (band)

variable {n m : Counts} {u v ℓ s y : Time} {p : History} {i : ℤ} {w C h : ℝ}

/-- Complete the path optimally at the lower cut and take a stay at the
upper cut if that clock rings. The stay can only increase the reward. -/
lemma post_add_continuation_le (hp : PathMaxima) (hs : ScoreMaxima) (hn : good n)
    (hq : path n (post y) (pre s) p) :
    pay p + continuation n s p.finish ≤ continuation n y p.start := by
  obtain ⟨q,hpath,hstart,he⟩ := continuation_path hp hs hn s p.finish
  have h := post_pay_le_continuation hp hs hn (Anchor.glue hq hpath hstart.symm).1
  rw [PathProof.pay_join, he] at h
  exact h

/-- The changed time interval is (u,v]. Even a departure at u is unchanged. -/
lemma continuation_eq_below (hp : PathMaxima) (hs : ScoreMaxima)
    (hn : good n) (hm : good m) (chg : Change n m u v i w) (hsu : s ≤ u) (j : ℤ) :
    continuation n s j = continuation m s j := by
  have dir {a b : Counts} (ha : good a) (hb : good b) (e : Change a b u v i w) :
      continuation a s j ≤ continuation b s j := by
    obtain ⟨q,hq,hstart,hpay⟩ := continuation_path hp hs ha s j
    have hq' : path b (pre s) (pre 0) q := by
      refine Anchor.transfer ha.1 hb.1 (Anchor.span_pre bot_le) hq ?_
      intro x hx _
      have hxs : -(s : ℝ) ≤ -(x : ℝ) := Prod.Lex.monotone_fst _ _ hx
      have hx' : x ≤ s := NNReal.coe_le_coe.mp (neg_le_neg_iff.mp hxs)
      exact Classical.byContradiction fun he => (e x _ he).1.1.not_ge (hx'.trans hsu)
    have hu := pay_le_continuation hp hs hb hq'
    rwa [hstart,hpay] at hu
  exact le_antisymm (dir hn hm chg) (dir hm hn chg.symm)

/-- Follow an m-optimum until its first affected decision, in decreasing
physical time. The transferred prefix ends before this decision. Wait
at its site to u in n, then use the unchanged field up to physical time u.
The bound only needs to hold at sites inside the band. -/
lemma continuation_wait (hp : PathMaxima) (hs : ScoreMaxima)
    (hn : good n) (hm : good m) (chg : Change n m u (u + ℓ) i w)
    (hC : 0 ≤ C) (hh : 0 ≤ h)
    (bound : ∀ x : Time, u ≤ x → x ≤ u + ℓ → ∀ z ∈ band i w,
      continuation m x z ≤ continuation m u z + C * ((ℓ : ℝ) + h))
    (t : Time) (j : ℤ) :
    continuation m t j ≤ continuation n t j + C * ((ℓ : ℝ) + h) := by
  obtain ⟨q,hq,hstart,hpay⟩ := continuation_path hp hs hm t j
  rw [← hpay]
  by_cases H : (affected m n t 0 q).Nonempty
  · obtain ⟨x,hx⟩ := (chg.symm.finite hm.1 hn.1 t 0 q).isCompact.exists_isGreatest H
    obtain ⟨hux,hband⟩ := chg.symm _ _ hx.1.2.2
    have I : pre x ∈ Icc (pre t) (pre 0) :=
      ⟨hx.1.1,(Anchor.pre_le_post _).trans hx.1.2.1⟩
    have L : IsLayer none (pre x) := .inl rfl
    obtain ⟨_,hr,hfin,hbeg,_⟩ := Anchor.cut_path hq L I
    have hpre := pay_add_continuation_le hp hs hn (Change.transfer_before hm.1 hn.1 hq hx)
    rw [hbeg,hstart,hfin] at hpre
    have hsuf : pay (q.restrict (pre x) (pre 0)) ≤ continuation m x (q.site (pre x)) :=
      pay_le_continuation hp hs hm hr
    have hlim := bound x hux.1.le hux.2 (q.site (pre x)) hband
    rw [← continuation_eq_below hp hs hn hm chg le_rfl (q.site (pre x))] at hlim
    have hw := continuation_mono hp hs hn hux.1.le (q.site (pre x))
    rw [PathProof.pay_split hq (Anchor.on_path hq L I)]
    linarith only [hpre,hsuf,hlim,hw]
  · have hq' : path n (pre t) (pre 0) q := by
      refine Anchor.transfer hm.1 hn.1 (Anchor.span_pre bot_le) hq ?_
      intro x hx hx'
      exact Classical.byContradiction fun he => H ⟨x,hx,hx',he⟩
    have hw := pay_le_continuation hp hs hn hq'
    rw [hstart] at hw
    exact hw.trans (le_add_of_nonneg_right (mul_nonneg hC (add_nonneg ℓ.2 hh)))

end TetrominoDeposition.Sh.Upright.IntegerContacts

end
