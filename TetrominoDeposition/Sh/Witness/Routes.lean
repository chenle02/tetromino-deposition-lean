/-
Le Chen. T:sh-order, I12c. Physical routes and normalized histories. Book, Chapter 20.
Adapt same_read, cons_pay, forward, backward from Sh/Bar.lean.
-/
module

public import TetrominoDeposition.Sh.UprightWitnessTarget
public import TetrominoDeposition.Bar.RingStep
public import TetrominoDeposition.Shells.CuttingPlanarity.JoinSites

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

open Cell
variable {w : Set Time} {cs : List ℤ} {q : ℤ}

lemma same_read : readers (cell true) = readers ((1,true) : Mark) := by
  rw [(cell_data true).2.1,Bar.edge_shape.2.1]
  rfl

lemma cons_pay (c : ℤ) (hc : c ∈ readers ((1,true) : Mark)) (q : ℤ) (cs : List ℤ)
    (eq : (q:ℝ)/4 = reward (3/4) cs) :
    ((weight ((1,true) : Mark) 0 c + q : ℤ) : ℝ)/4 = reward (3/4) (c :: cs) := by
  rw [Int.cast_add,add_div,eq,Bar.edge_shape.2.2 c hc]
  by_cases he : c = 0 <;> simp [reward,he] <;> ring

lemma forward (h : Route n edgeMarks s y w cs x q) :
    moves (3/4) n full s y w cs x ((q:ℝ)/4) := by
  induction h with
  | stop no =>
    exact ⟨⟨0,.stop fun v hv h => no v hv (Bar.edge_cover.mpr (cover_iff.mp h))⟩,by simp [reward]⟩
  | @step y w a i g c cs x q hu fire hit last read _ ih =>
    have hg : g = ((1,true) : Mark) := fire.2.symm
    subst g
    rw [Bar.edge_shape.1,Finset.mem_singleton] at hit
    obtain ⟨⟨k,hk⟩,eq⟩ := ih
    refine ⟨⟨_,.step hu (a:=i) (g:=cell true) ⟨fire.1,rfl⟩ ?_ ?_ ?_ hk⟩,?_⟩
    · rw [hit,(cell_data true).1]; simp
    · exact fun v hv h => last v hv (Bar.edge_cover.mpr (cover_iff.mp h))
    · rwa [same_read]
    · rw [hit]; exact cons_pay _ read _ _ eq

lemma backward (h : Route n (marks full) s y w cs x q) :
    ∃ k : ℤ, Route n edgeMarks s y w cs x k ∧ (k:ℝ)/4 = reward (3/4) cs := by
  induction h with
  | stop no =>
    exact ⟨0,.stop fun v hv h => no v hv (cover_iff.mpr (Bar.edge_cover.mp h)),by simp [reward]⟩
  | @step y w a i g c cs x q hu fire hit last read _ ih =>
    have hg : g = cell true := fire.2.symm
    subst g
    rw [(cell_data true).1,Finset.mem_singleton] at hit
    rw [same_read] at read
    obtain ⟨k,hk,eq⟩ := ih
    refine ⟨_,.step hu (a:=i) (g:=((1,true) : Mark)) ⟨fire.1,rfl⟩ ?_ ?_ read hk,?_⟩
    · rw [hit,Bar.edge_shape.1]; simp
    · exact fun v hv h => last v hv (cover_iff.mpr (Bar.edge_cover.mp h))
    · rw [hit]; exact cons_pay _ read _ _ eq

lemma realize (U : UprightPaths.{u}) (hn : good n) (hst : s ≤ t)
    (hp : quarter (pval n edgeMarks s t x y) = (a : WithBot ℝ)) :
    ∃ p, path n (pre t) (pre s) p ∧ p.start = y ∧ p.finish = x ∧ pay p = a := by
  obtain he|⟨v,he⟩ := Bar.pval_bot_or_int (n := n) (m := edgeMarks) (s := s) (t := t)
    (x := x) (y := y)
  · rw [he] at hp
    exact (WithBot.coe_ne_bot hp.symm).elim
  rw [he] at hp
  obtain ⟨cs,hc⟩ := ((passage_coe hn hst).mp (Bar.pval_coe.mp he)).1
  obtain ⟨p,h,hy,hx,_,hv⟩ := ((U.agreement n hn).2 s t hst y).1 x cs _ |>.mp (forward hc)
  exact ⟨p,h,hy,hx,hv.trans (WithBot.coe_injective hp)⟩

lemma dominates (U : UprightPaths.{u}) (hn : good n) (hst : s ≤ t) {p : History}
    (hp : path n (pre t) (pre s) p) :
    (pay p : WithBot ℝ) ≤ quarter (pval n edgeMarks s t p.finish p.start) := by
  obtain ⟨⟨q,hq⟩,he⟩ := (((U.agreement n hn).2 s t hst p.start).1 p.finish p.word (pay p)).mpr
    ⟨p,hp,rfl,rfl,rfl,rfl⟩
  obtain ⟨k,hk,he'⟩ := backward hq
  have hb := best_weight hn hst (x := p.finish) (y := p.start) (q := k) ⟨p.word,hk⟩
  obtain ⟨v,hv⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le hb))
  rw [← hv,WithBot.coe_le_coe] at hb
  rw [Bar.pval_coe.mpr hv.symm,he,← he']
  exact WithBot.coe_le_coe.mpr (div_le_div_of_nonneg_right (Int.cast_le.mpr hb) (by norm_num))

end TetrominoDeposition.Sh.Upright.Witness
