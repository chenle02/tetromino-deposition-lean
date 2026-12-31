/-
Le Chen. P:sh-chord, U1: the reach of a backward search, for any marks. Book, Chapter 20. The
reached sites form an interval, and its ends compose at a cut. The interval follows
Cell/ReachExchange and Cell/ReachInterval, which treat one cell.
-/
module

public import TetrominoDeposition.Sh.ChordTarget
public import TetrominoDeposition.Cell.PassageSum
public import TetrominoDeposition.Cell.Stay
public import TetrominoDeposition.Cell.Extent
public import TetrominoDeposition.Exchange.Proof

@[expose] public section
noncomputable section

open Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Reach

open Graphical Cell

variable {n : Counts} {b : Marks} {s r t : Time} {x y z : ℤ} {k : ℕ}

abbrev reached (n : Counts) (b : Marks) (s t : Time) (x y : ℤ) := passage n b s t x y ≠ ⊥

lemma of_route {cs : List ℤ} {q : ℤ} (h : Route n b s y (Ioc s t) cs x q) :
    reached n b s t x y := by
  rw [reached,ne_eq,passage_bot,← not_nonempty_iff_eq_empty,not_not]
  exact ⟨q,cs,h⟩

lemma iff_route : reached n b s t x y ↔ ∃ cs q, Route n b s y (Ioc s t) cs x q := by
  rw [reached,ne_eq,passage_bot,← not_nonempty_iff_eq_empty,not_not]
  exact exists_comm

lemma stays (hn : good n) (b : Marks) (hst : s ≤ t) (x : ℤ) : reached n b s t x x :=
  ne_bot_of_gt (WithBot.bot_lt_coe 0 |>.trans_le
    (show ((0:ℤ) : WithBot ℤ) ≤ passage n b s t x x from passage_stay hn hst))

lemma join (hn : good n) (hsr : s ≤ r) (hrt : r ≤ t)
    (h : reached n b s r x z) (g : reached n b r t z y) : reached n b s t x y := by
  obtain ⟨a,ha,_⟩ := optimal_weight hn hsr h
  obtain ⟨c,hc,_⟩ := optimal_weight hn hrt g
  have he := join_bound (b:=b) (x:=x) (y:=y) (z:=z) hn hsr hrt
  rw [ha,hc,← WithBot.coe_add] at he
  exact ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le he)

lemma through (hn : good n) (hsr : s ≤ r) (hrt : r ≤ t) (h : reached n b s t x y) :
    ∃ z, reached n b s r x z ∧ reached n b r t z y := by
  obtain ⟨cs,q,hq⟩ := iff_route.1 h
  obtain ⟨z,_,_,_,_,h₁,h₂,_⟩ := ((through_cut hn hsr hrt).1 cs q).1 hq
  exact ⟨z,of_route h₂,of_route h₁⟩

/-- A search that passes the site z on its right also reaches z, and is reached from z. -/
lemma cross (hn : good n) (hst : s ≤ t) (h : reached n b s t x y)
    (hy : y < z) (hx : z ≤ x) : reached n b s t z y ∧ reached n b s t x z := by
  obtain ⟨p,_,cs,hp⟩ := optimal_weight hn hst h
  obtain ⟨q,_,ds,hq⟩ := optimal_weight hn hst (stays hn b hst z)
  obtain ⟨_,_,_,_,h₁,h₂,_⟩ := Exchange.exchangeStarts n b hn.1 s t hst
    y z hy cs ds x z p q hp hq hx
  exact ⟨of_route h₁,of_route h₂⟩

lemma cross_left (hn : good n) (hst : s ≤ t) (h : reached n b s t x y)
    (hy : z < y) (hx : x ≤ z) : reached n b s t z y ∧ reached n b s t x z := by
  obtain ⟨p,_,cs,hp⟩ := optimal_weight hn hst h
  obtain ⟨q,_,ds,hq⟩ := optimal_weight hn hst (stays hn b hst z)
  obtain ⟨_,_,_,_,h₁,h₂,_⟩ := Exchange.exchangeStarts n b hn.1 s t hst
    z y hy ds cs z x q p hq hp hx
  exact ⟨of_route h₂,of_route h₁⟩

/-- The sign of a direction: true is right. -/
def dir (e : Bool) : ℤ := if e then 1 else -1

/-- Number of sites reached outwards from the output y. -/
def out (e : Bool) (n : Counts) (b : Marks) (s t : Time) (y : ℤ) : ℕ :=
  extent fun k => reached n b s t (y + dir e * k) y

lemma out_spec (hn : good n) (hst : s ≤ t) (e : Bool) :
    reached n b s t (y + dir e * k) y ↔ k ≤ out e n b s t y := by
  apply extent_spec (e := fun j : ℕ => reached n b s t (y + dir e * j) y)
  · simpa using stays hn b hst y
  · intro j h
    by_cases he : j = 0
    · simpa [he] using stays hn b hst y
    cases e
    · simp only [dir,Bool.false_eq_true,ite_false,Nat.cast_add,Nat.cast_one] at h ⊢
      exact (cross_left hn hst h (by omega) (by omega)).1
    · simp only [dir,ite_true,Nat.cast_add,Nat.cast_one] at h ⊢
      exact (cross hn hst h (by omega) (by omega)).1
  · have hf := starts_finite (b:=b) (y:=y) hn hst
    obtain ⟨a,ha⟩ := hf.bddAbove
    obtain ⟨c,hc⟩ := hf.bddBelow
    cases e
    · refine ⟨(y-c).toNat,fun h => ?_⟩
      have hle : c ≤ y + dir false * (((y-c).toNat+1:ℕ):ℤ) := hc h
      simp only [dir,Bool.false_eq_true,ite_false] at hle
      omega
    · refine ⟨(a-y).toNat,fun h => ?_⟩
      have hle : y + dir true * (((a-y).toNat+1:ℕ):ℤ) ≤ a := ha h
      simp only [dir,ite_true] at hle
      omega

lemma interval (hn : good n) (hst : s ≤ t) :
    reached n b s t x y ↔ y - out false n b s t y ≤ x ∧ x ≤ y + out true n b s t y := by
  rcases le_total x y with hl | hr
  · have he := out_spec (b:=b) (k:=(y-x).toNat) (y:=y) hn hst false
    rw [show y + dir false * ((y-x).toNat:ℤ) = x by simp only [dir]; norm_num; omega] at he
    rw [he]; omega
  · have he := out_spec (b:=b) (k:=(x-y).toNat) (y:=y) hn hst true
    rw [show y + dir true * ((x-y).toNat:ℤ) = x by simp only [dir]; norm_num; omega] at he
    rw [he]; omega

/-- Earlier starts reach more sites. -/
lemma grows (hn : good n) (hsr : s ≤ r) (hrt : r ≤ t) (h : reached n b r t x y) :
    reached n b s t x y := join hn hsr hrt (stays hn b hsr x) h

/-- **Composition.** The end over (s,t] is the end over (r,t] and then the end over (s,r]
from there. -/
lemma out_cut (hn : good n) (hsr : s ≤ r) (hrt : r ≤ t) (e : Bool) :
    out e n b s t y =
      out e n b r t y + out e n b s r (y + dir e * out e n b r t y) := by
  set j := out e n b r t y with hj
  set z := y + dir e * j with hz
  have hst := hsr.trans hrt
  apply le_antisymm
  · by_contra! hlt
    set k := out e n b s t y with hk
    have h : reached n b s t (y + dir e * k) y := (out_spec hn hst e).2 le_rfl
    obtain ⟨w,h₁,h₂⟩ := through hn hsr hrt h
    have hw := (interval hn hrt).1 h₂
    have far : reached n b s r (z + dir e * ((k - j : ℕ) : ℤ)) z := by
      have e1 : z + dir e * ((k - j : ℕ) : ℤ) = y + dir e * k := by
        rw [hz,Nat.cast_sub (by omega)]; ring
      rw [e1]
      rcases eq_or_ne w z with rfl | hne
      · exact h₁
      cases e
      · simp only [dir,Bool.false_eq_true,ite_false] at hz h₁ hne ⊢
        exact (cross_left hn hsr h₁ (by omega) (by omega)).2
      · simp only [dir,ite_true] at hz h₁ hne ⊢
        exact (cross hn hsr h₁ (by omega) (by omega)).2
    have := (out_spec hn hsr e).1 far
    omega
  · refine (out_spec hn hst e).1 (join hn hsr hrt (z := z) ?_ ((out_spec hn hrt e).2 le_rfl))
    have := (out_spec (b := b) (y := z) hn hsr e).2 le_rfl
    rwa [show y + dir e * ((j + out e n b s r z : ℕ) : ℤ) = z + dir e * (out e n b s r z : ℕ) by
      rw [hz]; push_cast; ring]

end TetrominoDeposition.Sh.Reach
