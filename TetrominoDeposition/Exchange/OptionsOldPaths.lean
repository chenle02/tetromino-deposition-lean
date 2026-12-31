/-
Le Chen. The two paths at a cut of positive weight, seen on the slab [0,N]:
near-maximal for the two classes of the count and apart up to the cut. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.OptionsFaces
public import TetrominoDeposition.Exchange.WitnessTarget
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange

open Graphical (Counts Time good)
open PriceSample
open Shells

variable {n : Counts} {b : Cell.Bits} {hor s : ℝ} {l : Ordered.Offers} {o : Cut}
  {Y : Cell.AxisZ}

/-- Class true is the path of the list, through o, and class false that of the one site,
through the next site. -/
theorem PathsAt.slab (hn : good n) (hY : Shifted n b hor.toNNReal Y) (hh : 0 ≤ hor)
    (h1 : o.1 ≤ hor) (h : PathsAt n b hor l o s) :
    ∃ p : Bool → History,
      Count.Reached hor Y (rewards l) ∧
      (∀ j, Contender (Count.whole hor Y) (Count.price (rewards l) j) s (p j)) ∧
      (p true).site (before o.1) = o.2 ∧ (p false).site (before o.1) = o.2+1 ∧
      ∀ c, IsLayer none c → before 0 ≤ c → c ≤ before o.1 →
        (p false).site c ≠ (p true).site c := by
  obtain ⟨-,-,-,k,p,q,hp,hq,hk,hj,sp,sq,hap,-,-,-,-,lp,lq⟩ := h
  have e0 : ((hor.toNNReal : Time) : ℝ) = hor := Real.coe_toNNReal _ hh
  have wp : Whole n b hor.toNNReal p := by unfold Whole; rw [e0]; exact hp
  have wq : Whole n b hor.toNNReal q := by unfold Whole; rw [e0]; exact hq
  have hc := contenders_count (l := l) (β := s) hn hY (p := fun j => if j then p else q)
    (by intro j; cases j; exacts [wq,wp]) (by
      intro j; cases j
      · refine ⟨(0 : Fin 1),hj.symm,?_⟩
        have e : mAVal n b hor.toNNReal (single l) = mJVal n b hor.toNNReal l := single_mAVal
        change mAVal n b hor.toNNReal (single l) - (0 + q.reward) ≤ s
        rw [e,zero_add]; exact lq
      · exact ⟨k,hk,lp⟩)
  rw [e0] at hc
  have e1 : before o.1 = moveLayer (hor.toNNReal:ℝ) (before (-(hor-o.1))) := by
    rw [moveLayer_before,e0]; congr 1; ring
  refine ⟨fun j => toSlab hor.toNNReal (if j then p else q),hc.1,hc.2,?_,?_,?_⟩
  · rw [e1,toSlab_site]; exact sp
  · rw [e1,toSlab_site]; exact sq
  · intro c hc h0 h2
    obtain ⟨d,rfl⟩ : ∃ d, moveLayer (hor.toNNReal:ℝ) d = c := ⟨_,moveLayer_neg'⟩
    rw [e1,moveLayer_le] at h2
    have e2 : before 0 = moveLayer (hor.toNNReal:ℝ) (before (-hor)) := by
      rw [moveLayer_before,e0]; congr 1; ring
    rw [e2,moveLayer_le] at h0
    have hd : IsLayer none d := by
      have := moveLayer_isLayer (s := -(hor.toNNReal:ℝ)) hc
      rwa [moveLayer_neg] at this
    have h3 : before (-(hor-o.1)) ≤ before 0 := by
      rw [before,before,Prod.Lex.toLex_le_toLex]
      rcases (show -(hor-o.1) ≤ 0 by linarith).lt_or_eq with g | g
      · exact .inl g
      · exact .inr ⟨g,le_rfl⟩
    have r (u : History) (hu : u.Across (pastAxis n b) none (before (-hor)) (before 0)) :=
      ((CuttingPlanarity.cutting _).1 u none hu.1 (before (-hor)) (before (-(hor-o.1)))
        (.inl rfl) (.inl rfl) ⟨hu.2.1.le,h0.trans h2,h3.trans_eq hu.2.2.symm⟩).2 d ⟨h0,h2⟩
    have rp := r p hp
    have rq := r q hq
    change (toSlab hor.toNNReal q).site _ ≠ (toSlab hor.toNNReal p).site _
    rw [toSlab_site,toSlab_site]
    exact fun e => hap d ⟨⟨hd,h0,h2⟩,⟨hd,h0,h2⟩,rp.trans (e.symm.trans rq.symm)⟩

end TetrominoDeposition.Exchange
