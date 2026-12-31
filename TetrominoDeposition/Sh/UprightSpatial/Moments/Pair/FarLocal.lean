/-
Le Chen. I8b. Book, Chapter 20. Adapted from SQ1 Q9, Sh/Spatial/Pair/FarLocal.lean.
-/
module
public import TetrominoDeposition.Sh.UprightSpatial.Moments.Parts

public import TetrominoDeposition.Sh.UprightSpatial.Positions.CountWindow

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open Set

namespace TetrominoDeposition.Sh.UprightSpatial.Moments.PairBound

open Upright
open Upright.Spatial (sites count)
open Positions
open Graphical Shells
open Anchor (pre)
open IntegerContacts (Change RegularWindow affected continuation continuation_path pay_le_continuation)

variable {x y : Counts} {s u v R : Time} {w h : ℝ} {i z j : ℤ}

/-- Either continuation starting farther than 700R from i has the same
value on both records. The travel test only needs the old clocks x. -/
lemma far_continuation (hp : PathMaxima) (hs : ScoreMaxima)
    (hx : good x) (hy : good y) (ch : Change y x u v z w)
    (H : RegularWindow x s R i (400*R) h)
    (hR : h ≤ (R:ℝ)) (hlo : s-R ≤ u) (hv : v ≤ s)
    (hw : w+1 ≤ h) (hz : |(z:ℝ)-i| ≤ 300*R) (hfar : 700*(R:ℝ) < |(i:ℝ)-j|) :
    continuation y s j = continuation x s j := by
  have dir {a b : Counts} (ha : good a) (hb : good b) (hch : Change a b u v z w)
      (old : x = a ∨ x = b) : continuation a s j ≤ continuation b s j := by
    obtain ⟨q,hq,hstart,hpay⟩ := continuation_path hp hs ha s j
    by_cases he : (affected a b s 0 q).Nonempty
    · obtain ⟨r,hr⟩ := (hch.finite ha.1 hb.1 s 0 q).isCompact.exists_isGreatest he
      obtain ⟨hu,hband⟩ := hch _ _ hr.1.2.2
      have I : pre r ∈ Icc (pre s) (pre 0) :=
        ⟨hr.1.1,(Anchor.pre_le_post _).trans hr.1.2.1⟩
      obtain ⟨hfirst,_,hfin,hbeg,_⟩ := Anchor.cut_path hq (.inl rfl) I
      have hold : path x (pre s) (pre r) (q.restrict (pre s) (pre r)) := by
        rcases old with ho|ho
        · rw [ho]; exact hfirst
        · rw [ho]
          exact Change.transfer_before ha.1 hb.1 hq hr
      have hnear : |((q.restrict (pre s) (pre r)).finish:ℝ) - i| ≤ 400 * R := by
        rw [hfin]
        exact RegularWindow.nearby hz ((show |(q.site (pre r):ℝ)-z| ≤ w from hband).trans
          (by linarith only [hw,hR]))
      have hd := window_travel H hx hR (hlo.trans hu.1.le) (hu.2.trans hv) le_rfl hold (.inl hnear)
      rw [hbeg,hstart] at hd
      rw [abs_sub_comm] at hnear
      have hdist := (abs_sub_le (i:ℝ) ((q.restrict (pre s) (pre r)).finish:ℝ) (j:ℝ)).trans
        (add_le_add hnear hd)
      exact False.elim (hfar.not_ge (hdist.trans_eq (by ring)))
    · have hq' : path b (pre s) (pre 0) q := by
        refine Anchor.transfer ha.1 hb.1 (Anchor.span_pre bot_le) hq ?_
        exact fun r h₁ h₂ => Classical.byContradiction fun ne => he ⟨r,h₁,h₂,ne⟩
      have hu := pay_le_continuation hp hs hb hq'
      rwa [hstart,hpay] at hu
  exact le_antisymm (dir hy hx ch (.inr rfl)) (dir hx hy ch.symm (.inl rfl))

end TetrominoDeposition.Sh.UprightSpatial.Moments.PairBound
