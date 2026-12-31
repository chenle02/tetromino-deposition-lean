/- Le Chen. X4, B5. Square windows, Chapter 20. -/
module

public import TetrominoDeposition.Sh.Vacancy.SquareWindows.Floors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open Set MeasureTheory
open scoped Classical

namespace TetrominoDeposition.Sh.Vacancy.SquareWindows
open Graphical Shells Anchor

variable {s t : Trial} {V : Windows} {L : ℝ} {a : Bool → ℝ} {h : ℝ}
  {J : Bool} {β u w : ℝ} {y x : ℤ} {e : ℝ}

abbrev edge (s : Trial) (β : ℝ) := boundary (dataAt s) (priceAt s β) s.o.2
def west (s : Trial) := ((dataAt s).A s.o.2).unbotD 0
def east (s : Trial) (β : ℝ) := ((dataAt s).B (s.o.2+1)).unbotD 0 + priceAt s β

lemma edge_iff_bids (s : Trial) (β : ℝ) :
    edge s β ↔ bid s β false 0 < bid s β true 0 ∧ bid s β true 1 < bid s β false 1 := by
  rw [bidA,bidA,bidB,bidB,add_zero]
  rfl

lemma scores (he : edge s β) :
    bid s β true 0 = ↑(west s) ∧ bid s β false 1 = ↑(east s β) := by
  rw [bidA,bidB,add_zero]
  unfold west east
  obtain ⟨u,hu⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt (bot_le.trans_lt he.1))
  have hn : (dataAt s).B (s.o.2+1) ≠ ⊥ := by
    intro eq
    have e := he.2
    rw [eq,WithBot.bot_add] at e
    exact e.not_ge bot_le
  obtain ⟨w,hw⟩ := WithBot.ne_bot_iff_exists.mp hn
  rw [← hu,← hw,← WithBot.coe_add]
  exact ⟨rfl,rfl⟩

lemma Link.strictBid (d : Link s t V L a h) (hL : 1 ≤ L) (hs : Step x y e)
    {K : Bool} (lt : bid s β K x < bid s β J x) (eq : bid s β J x = ↑u)
    (low : floorBid s β L y ≤ u + e) :
    bid t β K x < bid t β J x ∧
    bid t β J x = ↑(u + (floorBid t β L y - floorBid s β L y)) := by
  have e₁ := d.bids hL hs β J
  have e₂ := d.bids hL hs β K
  have eq' : bid s β J x + ↑e = ↑(u+e) := by rw [eq,WithBot.coe_add]
  have hi : (↑(floorBid s β L y) : WithBot ℝ) ≤ bid s β J x + ↑e :=
    by rw [eq',WithBot.coe_le_coe]; exact low
  constructor
  · exact (WithBot.add_lt_add_iff_right WithBot.coe_ne_bot).mp
      ((e₁.rival e₂ hi).1.mp ((WithBot.add_lt_add_iff_right WithBot.coe_ne_bot).mpr lt))
  have eqt := e₁.exact_value eq' low
  have f := congrArg (fun k : WithBot ℝ => k + ↑(-e)) eqt
  simp only [add_assoc,← WithBot.coe_add,add_neg_cancel,WithBot.coe_zero,add_zero] at f
  rw [f]
  congr 1
  ring

def plusA (b : Bool) : ℝ := if b then 1 else 0
def plusB (b : Bool) : ℝ := if b then 0 else 1
def missingOffset (b : Bool) (u w : ℝ) : ℤ :=
  if b then (if u + 1 > w then 1 else 0) else (if w + 1 > u then -1 else 0)
def reward (b : Bool) (u w : ℝ) : ℝ := min (u + plusA b) (w + plusB b)

lemma missingOffset_steps (b : Bool) (u w : ℝ) :
    Step 0 (missingOffset b u w) (plusA b) ∧ Step 1 (missingOffset b u w) (plusB b) := by
  cases b
  · have h : Step 0 (-1) 0 := slideLeft 0
    have z : Step 1 (-1) 1 := launched (Or.inr rfl) (m := 0) (by decide) (Or.inr rfl)
    have v : Step 1 0 1 := launched (Or.inr rfl) (m := 0) (by decide) (Or.inl rfl)
    simp only [missingOffset,plusA,plusB,Bool.false_eq_true,ite_false]
    split
    · exact ⟨h,z⟩
    exact ⟨idle 0,v⟩
  simp only [missingOffset,plusA,plusB,ite_true]
  split
  · exact ⟨launched (Or.inl rfl) (m := 1) (by decide) (Or.inl rfl),idle 1⟩
  exact ⟨launched (Or.inl rfl) (m := 0) (by decide) (Or.inl rfl),slideLeft 1⟩

lemma Link.missingOffset_scores (d : Link s t V L a h) (hL : 1 ≤ L) (he : edge s β)
    (b : Bool) (hy : y = missingOffset b (west s) (east s β))
    (low : floorBid s β L y ≤ reward b (west s) (east s β)) :
    edge t β ∧ missingOffset b (west t) (east t β) = y ∧
      reward b (west t) (east t β) - floorBid t β L y =
      reward b (west s) (east s β) - floorBid s β L y := by
  have hs := missingOffset_steps b (west s) (east s β)
  rw [← hy] at hs
  obtain ⟨lt,gt⟩ := (edge_iff_bids _ _).mp he
  obtain ⟨eu,ew⟩ := scores he
  obtain ⟨l,u'⟩ := d.strictBid hL hs.1 lt eu (low.trans (min_le_left _ _))
  obtain ⟨r,w'⟩ := d.strictBid hL hs.2 gt ew (low.trans (min_le_right _ _))
  have he' := (edge_iff_bids _ _).mpr ⟨l,r⟩
  obtain ⟨u'',w''⟩ := scores he'
  rw [u'',WithBot.coe_eq_coe] at u'
  rw [w'',WithBot.coe_eq_coe] at w'
  refine ⟨he',?_⟩
  rw [u',w']
  constructor
  · rw [hy]
    unfold missingOffset
    split_ifs <;> first | rfl | exfalso; linarith
  unfold reward
  rw [min_def,min_def]
  split_ifs <;> linarith

end TetrominoDeposition.Sh.Vacancy.SquareWindows
