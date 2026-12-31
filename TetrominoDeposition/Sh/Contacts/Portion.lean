/-
Le Chen. T:sh-order. Split around a changed interval on both layers. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Contacts.Affected

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Contacts

open Graphical

open Shells
open Anchor (pre post path pay used)
open AnchorTest (band)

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
    · rw [Anchor.pay_split h (Anchor.on_path h ly I),
        Anchor.pay_split ha (Anchor.on_path ha lx J)]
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

end TetrominoDeposition.Sh.Contacts
