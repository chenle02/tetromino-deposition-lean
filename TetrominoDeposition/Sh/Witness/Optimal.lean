/-
Le Chen. T:sh-order, I12c. Optimal ordinary prefixes, continuations and free totals.
Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Witness.Winners
public import TetrominoDeposition.Sh.Witness.Routes

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Witness

open Graphical Shells
open Anchor (pre)
open Bar (edgeMarks pval hMax)
open Ages.Insert (addRing)

universe u

variable {n : Counts} {r H s t : Time} {l : Ordered.Offers} {x y z i : ℤ}
  {d : Datum} {a b j K R L : ℝ}

def ticket (l : Ordered.Offers) := Free l.site l.offer

lemma ticket_iff {p : History} :
    scored (ticket l) p a ↔ ∃ k, l.site k = p.start ∧ a = l.offer k + pay p := by
  constructor
  · rintro ⟨v,⟨s,t,⟨k,hs,ho⟩,ht,hv⟩,ha⟩
    have : (0:ℝ) = t := WithBot.coe_injective ht
    exact ⟨k,hs,by rw [ha,hv,← this,add_zero,ho]⟩
  rintro ⟨k,hs,ha⟩
  exact ⟨_,⟨_,0,⟨k,hs,rfl⟩,rfl,(add_zero _).symm⟩,ha⟩

lemma ticket_eq (d : Datum) (c : Bool) : d.offers c = ticket (menu d.list c) := by
  cases c <;> rfl

lemma arr_ge (U : UprightPaths.{u}) (hn : good n) (hr : r ≤ H) {p : History}
    (h : path n (pre H) (pre r) p) (hs : scored (ticket l) p a) :
    (a : WithBot ℝ) ≤ arr n r H l p.finish := by
  obtain ⟨k,hk,rfl⟩ := ticket_iff.mp hs
  rw [WithBot.coe_add]
  refine le_trans ?_ (Finset.le_sup (f := fun k => (↑(l.offer k):WithBot ℝ) +
    quarter (pval n edgeMarks r H p.finish (l.site k))) (Finset.mem_univ k))
  rw [hk]
  exact add_le_add le_rfl (dominates U hn hr h)

lemma arr_attained (U : UprightPaths.{u}) (hn : good n) (hr : r ≤ H)
    (ha : arr n r H l x = (a : WithBot ℝ)) :
    ∃ p, path n (pre H) (pre r) p ∧ p.finish = x ∧ scored (ticket l) p a := by
  obtain ⟨k,hk⟩ := choice l (fun k => (↑(l.offer k):WithBot ℝ) +
    quarter (pval n edgeMarks r H x (l.site k)))
  rw [arr,hk] at ha
  obtain ⟨v,hv⟩ := WithBot.ne_bot_iff_exists.mp (show
    quarter (pval n edgeMarks r H x (l.site k)) ≠ ⊥ from fun e =>
      WithBot.coe_ne_bot (ha.symm.trans (by rw [e,WithBot.add_bot])))
  obtain ⟨p,hp,hs,hf,he⟩ := realize U hn hr hv.symm
  rw [← hv,← WithBot.coe_add] at ha
  exact ⟨p,hp,hf,ticket_iff.mpr ⟨k,hs.symm,by rw [he,WithBot.coe_inj.mp ha]⟩⟩

lemma rest (U : UprightPaths.{u}) (hn : good n) (r : Time) (x : ℤ) :
    ∃ p, path n (pre r) (pre 0) p ∧ p.start = x ∧ pay p = cont n r x ∧
      ∀ q, path n (pre r) (pre 0) q → q.start = x → pay q ≤ pay p := by
  have hg := Bar.hMax_isGreatest (m := edgeMarks) hn r x
  obtain ⟨y,hy⟩ := hg.1
  obtain ⟨p,hp,hx,_,he⟩ := realize U hn bot_le ((congrArg quarter hy).trans (cont_coe hn r x).symm)
  refine ⟨p,hp,hx,he,?_⟩
  intro q hq h
  rw [he,← WithBot.coe_le_coe,cont_coe hn]
  have ht := dominates U hn bot_le hq
  rw [h] at ht
  exact ht.trans (qle.mpr (hg.2 ⟨q.finish,rfl⟩))

lemma high_best (U : UprightPaths.{u}) (hn : good n) (H : Time) (l : Ordered.Offers) :
    IsGreatest (totals n (pre H) (pre 0) (ticket l)) ((high n H l).unbotD 0) := by
  obtain ⟨k,hk⟩ := choice l (fun k => (↑(l.offer k):WithBot ℝ) +
    quarter (hMax n edgeMarks H (l.site k)))
  constructor
  · obtain ⟨p,hp,hs,hv,_⟩ := rest U hn H (l.site k)
    refine ⟨p,hp,ticket_iff.mpr ⟨k,hs.symm,?_⟩⟩
    rw [high,hk,← cont_coe hn,hv,← WithBot.coe_add]
    rfl
  rintro v ⟨p,hp,hs⟩
  obtain ⟨i,hi,rfl⟩ := ticket_iff.mp hs
  obtain ⟨q,_,_,he,hb⟩ := rest U hn H (l.site i)
  rw [← WithBot.coe_le_coe,high_coe hn,WithBot.coe_add]
  refine le_trans ?_ (Finset.le_sup (f := fun k => (↑(l.offer k):WithBot ℝ) +
    quarter (hMax n edgeMarks H (l.site k))) (Finset.mem_univ i))
  rw [← cont_coe hn,← he]
  exact add_le_add le_rfl (WithBot.coe_le_coe.mpr (hb p hp hi.symm))

end TetrominoDeposition.Sh.Upright.Witness
