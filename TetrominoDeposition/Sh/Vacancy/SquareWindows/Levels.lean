/- Le Chen. X4, B5. Square windows, Chapter 20. -/
module

public import TetrominoDeposition.Sh.Vacancy.SquareWindows.Above
public import TetrominoDeposition.Sh.Vacancy.SquareWindows.Options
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
  {J : Bool} {x y : ℤ} {v e : ℝ}

abbrev dataAt (s : Trial) := atAge s.n s.T s.A s.B s.o.1
def priceAt (s : Trial) (β : ℝ) := β + delta s.n s.T s.A s.B
def fee (s : Trial) (β : ℝ) (J : Bool) := if J then 0 else priceAt s β
def floorAt (s : Trial) (β L : ℝ) := max (s.best true) (s.best false + priceAt s β) - L
def floorBid (s : Trial) (β L : ℝ) (y : ℤ) := floorAt s β L - height (dataAt s) (s.o.2 + y)

def bid (s : Trial) (β : ℝ) (J : Bool) (x : ℤ) : WithBot ℝ :=
  arrival s.n (s.cls J) (pre s.T) (cut s) (s.o.2+x) + ↑(fee s β J)

lemma bidA (s : Trial) (β : ℝ) (x : ℤ) :
    bid s β true x = (dataAt s).A (s.o.2+x) := by
  simp only [bid,fee,ite_true,WithBot.coe_zero,add_zero]
  rfl

lemma bidB (s : Trial) (β : ℝ) (x : ℤ) :
    bid s β false x = (dataAt s).B (s.o.2+x) + ↑(priceAt s β) := rfl

lemma floor_eq (s : Trial) (β L : ℝ) (J : Bool) :
    floorAt s β L - fee s β J = s.best J + max 0 β - L - (if J then 0 else β) := by
  have e : priceAt s β = β + (s.best true - s.best false) := rfl
  unfold floorAt fee
  rw [e,show s.best false + (β + (s.best true - s.best false)) = s.best true + β by ring,
    show max (s.best true) (s.best true + β) = s.best true + max 0 β by
      rw [add_max,add_zero]]
  cases J <;> simp
  ring

lemma high_iff (hs : s.Valid) (β L w : ℝ) :
    (↑(floorBid s β L y + w) : WithBot ℝ) ≤ bid s β J x + ↑e ↔
    ∃ v, Split s J x y v ∧ floorAt s β L - fee s β J + w ≤ v + e := by
  let i := s.o.2+x
  let k := s.o.2+y
  have hc := Observe.face_span s.T s.o.1
  obtain ⟨u,eu,hu⟩ := cont_max hs.1 ⟨hc.1,(full_span s.T).2.1,hc.2.2,le_rfl⟩ k
  have eh : height (dataAt s) (s.o.2+y) = u := by
    change (continuation s.n (cut s) (post 0) k).unbotD 0 = _
    rw [eu]; rfl
  unfold floorBid bid
  rw [eh]
  constructor
  · intro le
    obtain ⟨r,p,er,hp,hr,hx⟩ := attained hs.1 (s.cls J) (a := pre s.T) (c := cut s)
      (x := i) (fun eb => by
        change (↑(floorAt s β L - u + w) : WithBot ℝ) ≤
          arrival s.n (s.cls J) (pre s.T) (cut s) i + ↑(fee s β J) + ↑e at le
        rw [eb,WithBot.bot_add,WithBot.bot_add] at le
        exact WithBot.coe_ne_bot (le_bot_iff.mp le))
    change arrival s.n (s.cls J) (pre s.T) (cut s) (s.o.2+x) = _ at er
    rw [er,← WithBot.coe_add,← WithBot.coe_add,WithBot.coe_le_coe] at le
    obtain ⟨q,hq,hy,eq⟩ := hu.1
    exact ⟨_,⟨p,q,r,hp,hq,hr,hx,hy,rfl⟩,by linarith⟩
  rintro ⟨v,⟨p,q,r,hp,hq,hr,hx,hy,rfl⟩,le⟩
  have low := arrival_le (arrival_best hs.1 (s.cls J) _ _ _) ⟨p,hp,hr,hx⟩
  have hi : pay q ≤ u := hu.2 ⟨q,hq,hy,rfl⟩
  refine le_trans ?_ (add_le_add_left (add_le_add_left low _) _)
  rw [← WithBot.coe_add,← WithBot.coe_add,WithBot.coe_le_coe]
  linarith

lemma Link.high (d : Link s t V L a h) (hL : 1 ≤ L) (he : Step x y e)
    (β w : ℝ) (hw : 0 ≤ w)
    (le : (↑(floorBid s β L y + w) : WithBot ℝ) ≤ bid s β J x + ↑e) :
    (↑(floorBid t β L y + w) : WithBot ℝ) ≤ bid t β J x + ↑e := by
  obtain ⟨v,hv,low⟩ := (high_iff d.left β L w).mp le
  rw [floor_eq] at low
  have hh : s.best J - 5*L ≤ v + e := by
    have hi : (if J then (0 : ℝ) else β) ≤ max 0 β := by
      split
      · exact le_max_left _ _
      exact le_max_right _ _
    linarith
  obtain ⟨v',hv',le'⟩ := d.send he hv hh
  refine (high_iff d.right β L w).mpr ⟨v',hv',?_⟩
  rw [floor_eq,d.best_eq hL J]
  linarith

lemma Link.bids (d : Link s t V L a h) (hL : 1 ≤ L) (he : Step x y e)
    (β : ℝ) (J : Bool) :
    Above (floorBid s β L y) (floorBid t β L y) (bid s β J x + ↑e) (bid t β J x + ↑e) :=
  fun w hw => ⟨d.high hL he β w hw,d.symm.high hL he β w hw⟩

lemma Link.waits (d : Link s t V L a h) (hL : 1 ≤ L) (hy : y = x ∨ y = x-1)
    (β : ℝ) (J : Bool) :
    Above (floorBid s β L y) (floorBid t β L y) (bid s β J x) (bid t β J x) := by
  have hh : Step x y 0 := hy.elim (fun e => e.symm ▸ idle x) (fun e => e.symm ▸ slideLeft x)
  simpa only [WithBot.coe_zero,add_zero] using d.bids hL hh β J

end TetrominoDeposition.Sh.Vacancy.SquareWindows
