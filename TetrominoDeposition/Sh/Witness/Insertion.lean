/-
Le Chen. T:sh-order, I12c. One insertion at a quiet cut. Book, Chapter 20. The ring
update uses the open-window argument of Bar.jumpInsert_of.
-/
module

public import TetrominoDeposition.Sh.Witness.Winners
public import TetrominoDeposition.Sh.Witness.Survival
public import TetrominoDeposition.Bar.InsertProofRoutes
public import TetrominoDeposition.Bar.JumpSteps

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

def extra (d : Datum) (i : ℤ) := addRing i d.r d.m

lemma good_extra (hq : d.Quiet) (i) : good (extra d i) :=
  Exchange.PriceTable.InsertChain.good_addRing hq.1 (cut_range hq).1 hq.2.2.2

lemma arr_extra (hq : d.Quiet) (i : ℤ) (l : Ordered.Offers) :
    arr (extra d i) d.r d.H l = arr d.m d.r d.H l := by
  funext x
  unfold arr
  refine Finset.sup_congr rfl fun k _ => ?_
  unfold pval extra
  rw [(Bar.insertAvoid d.m hq.1 i d.r d.r d.H x (l.site k)).1 (.inl le_rfl)]

lemma update (hq : d.Quiet) (i : ℤ) :
    hMax (extra d i) edgeMarks d.r =
      Bar.contArr Bar.stay Bar.move i (hMax d.m edgeMarks d.r) := by
  have hr : ring (extra d i) i d.r :=
    Exchange.PriceIdentity.ring_addRing_self hq.1.1 (cut_range hq).1
  rw [Bar.hMax_ring (good_extra hq i) hr]
  refine congrArg (Bar.contArr Bar.stay Bar.move i) ?_
  funext y
  rw [← Bar.hOpen_quiet (hq.2.2.2 y)]
  unfold Bar.hOpen extra
  refine congrArg sSup (congrArg range (funext fun x => ?_))
  rw [(Bar.insertAvoid d.m hq.1 i d.r 0 d.H x y).2]

lemma update_real (hq : d.Quiet) (i x : ℤ) :
    cont (extra d i) d.r x = if x = i then
      max (cont d.m d.r i + 1)
        (max (cont d.m d.r (i-1) + 3/4) (cont d.m d.r (i+1) + 3/4))
      else cont d.m d.r x := by
  have hm (a b : WithBot ℝ) : quarter (max a b) = max (quarter a) (quarter b) := by
    rcases le_total a b with h|h
    · rw [max_eq_right h,max_eq_right (qle.mpr h)]
    rw [max_eq_left h,max_eq_left (qle.mpr h)]
  apply WithBot.coe_injective
  rw [cont_coe (good_extra hq i),update hq,Bar.contArr]
  split
  · rw [hm,hm,qadd,qadd,qadd,← cont_coe hq.1,← cont_coe hq.1,← cont_coe hq.1]
    have hs : quarter (Bar.stay : WithBot ℝ) = ↑(1:ℝ) := by
      change (↑((4:ℝ)/4) : WithBot ℝ) = ↑(1:ℝ)
      norm_num
    have h₃ : quarter (Bar.move : WithBot ℝ) = ↑((3:ℝ)/4) := rfl
    rw [hs,h₃]
    simp only [WithBot.coe_max,WithBot.coe_add]
  exact (cont_coe hq.1 _ _).symm

lemma up (hq : d.Quiet) (i x : ℤ) : cont d.m d.r x ≤ cont (extra d i) d.r x := by
  rw [update_real hq]
  split
  · subst x; exact le_max_of_le_left (by linarith)
  exact le_rfl

lemma down (hq : d.Quiet) (hR : 0 ≤ R) (hn : Near d R) (hi : |i-d.o.2| ≤ 1) (x : ℤ) :
    cont (extra d i) d.r x ≤ cont d.m d.r x + (1+R) := by
  rw [update_real hq]
  split
  · subst x
    have h₁ := (abs_le.mp (hn (i-1) i (by rw [abs_le] at hi ⊢; omega) hi)).2
    have h₂ := (abs_le.mp (hn (i+1) i (by rw [abs_le] at hi ⊢; omega) hi)).2
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  linarith

lemma high_mono (hq : d.Quiet) (l : Ordered.Offers) (i : ℤ) :
    high d.m d.H l ≤ high (extra d i) d.H l := by
  obtain ⟨x,v,ha,hv⟩ := top_at hq.1 (cut_range hq).2.le l
  have hl := val_le (good_extra hq i) (cut_range hq).2.le l x
  rw [arr_extra hq,ha] at hl
  rw [← high_coe hq.1,hv,WithBot.coe_add]
  exact (add_le_add le_rfl (WithBot.coe_le_coe.mpr (up hq i x))).trans hl

end TetrominoDeposition.Sh.Upright.Witness
