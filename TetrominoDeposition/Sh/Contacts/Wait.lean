/-
Le Chen. T:sh-order. Waiting at the first affected decision. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Contacts.Portion
public import TetrominoDeposition.Sh.Contacts.ShortClock

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Contacts

open Graphical Shells
open Anchor (pre post path pay)
open AnchorTest (band)

variable {n m : Counts} {u v ℓ s y : Time} {p : History} {i : ℤ} {w C h : ℝ}

/-- Complete the path optimally at the lower cut and take a stay at the
upper cut if that clock rings. The stay can only increase the reward. -/
lemma post_add_continuation_le (hp : PathMaxima) (hs : ScoreMaxima) (hn : good n)
    (hq : path n (post y) (pre s) p) :
    pay p + continuation n s p.finish ≤ continuation n y p.start := by
  obtain ⟨q,hpath,hstart,he⟩ := continuation_path hp hs hn s p.finish
  have h := post_pay_le_continuation hp hs hn (Anchor.glue hq hpath hstart.symm).1
  rw [Anchor.pay_join, he] at h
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
    rw [Anchor.pay_split hq (Anchor.on_path hq L I)]
    linarith only [hpre,hsuf,hlim,hw]
  · have hq' : path n (pre t) (pre 0) q := by
      refine Anchor.transfer hm.1 hn.1 (Anchor.span_pre bot_le) hq ?_
      intro x hx hx'
      exact Classical.byContradiction fun he => H ⟨x,hx,hx',he⟩
    have hw := pay_le_continuation hp hs hn hq'
    rw [hstart] at hw
    exact hw.trans (le_add_of_nonneg_right (mul_nonneg hC (add_nonneg ℓ.2 hh)))

end TetrominoDeposition.Sh.Contacts
