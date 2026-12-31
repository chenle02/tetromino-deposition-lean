/-
Le Chen. The affine score on a sticky slab and its winning start. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.StickyClock
public import TetrominoDeposition.Cell.LegBound
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ages

open Graphical Cell

namespace Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω}
  {a p u q q' : ℝ} {x y : ℤ}

lemma d_pos (X : Diagram Ω) : 0 < X.d :=
  Real.sqrt_pos.mpr X.pos

lemma HasScore.unique (h : X.HasScore a p u x y ω q)
    (h' : X.HasScore a p u x y ω q') : q = q' := by
  obtain ⟨k,hk,rfl⟩ := h
  obtain ⟨j,hj,rfl⟩ := h'
  rw [WithBot.coe_inj.mp (hk.symm.trans hj)]

lemma HasScore.tilt (h : X.HasScore a p u x y ω q) (v : ℝ) :
    X.HasScore a p v x y ω (q + (v-u) * ((x : ℝ) - y)) := by
  obtain ⟨k,hk,rfl⟩ := h
  exact ⟨k,hk,by ring⟩

lemma HasScore.add_tilt (h : X.HasScore a p u x y ω q) (l : ℝ) :
    X.HasScore a p (u+l) x y ω (q + l * ((x : ℝ) - y)) := by
  simpa only [add_sub_cancel_left] using h.tilt (u+l)

lemma HasScore.sub_tilt (h : X.HasScore a p u x y ω q) (l : ℝ) :
    X.HasScore a p (u-l) x y ω (q - l * ((x : ℝ) - y)) := by
  simpa only [sub_eq_add_neg,neg_mul] using h.add_tilt (-l)

lemma scaled_pay (X : Diagram Ω) (p u : ℝ) (x y k : ℤ) :
    X.d * ((k : ℝ) + (u / X.d) * ((x : ℝ) - y)) - X.drift * p =
      X.d * k - X.drift * p + u * ((x : ℝ) - y) := by
  rw [mul_add,← mul_assoc,mul_div_cancel₀ _ X.d_pos.ne']
  ring

lemma HasScore.le_score (h : X.HasScore a p u x y ω q)
    (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) : q ≤ X.score a p u y ω := by
  obtain ⟨k,hk,rfl⟩ := h
  let w := X.slab a p
  have hl : leg (X.N ω) (marks (X.B ω)) w.val.1 w.val.2 x y (u / X.d)
      (k + (u / X.d) * ((x : ℝ) - y)) := ⟨k,hk.ge,rfl⟩
  rw [← scaled_pay]
  exact sub_le_sub (mul_le_mul_of_nonneg_left
    (hl.to_output (v := w) hn hd) X.d_pos.le) le_rfl

/-- Take the least winning offset of the physical search. -/
lemma score_winner (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) (a p u : ℝ) (y : ℤ) :
    ∃ x : ℤ, X.HasScore a p u x y ω (X.score a p u y ω) := by
  obtain ⟨k,hk,he⟩ := (least_winner (b := marks (X.B ω)) (w := X.slab a p)
    (z := y) (side := .output) (u := u / X.d) hn hd).1
  let i := (scores (X.N ω) (marks (X.B ω)) y (X.slab a p) .output (u / X.d)).2
  refine ⟨y+i,k,hk,?_⟩
  rw [score,← he,pay,← offset_tilt .output y]
  exact X.scaled_pay p u (y+i) y k

lemma score_isGreatest (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) (a p u : ℝ) (y : ℤ) :
    IsGreatest {q | ∃ x, X.HasScore a p u x y ω q} (X.score a p u y ω) :=
  ⟨score_winner hn hd a p u y, fun _ ⟨_,h⟩ => h.le_score hn hd⟩

end Diagram

end TetrominoDeposition.Ages
