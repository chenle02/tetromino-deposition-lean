/-
Le Chen. T:sh-order. Uncrossing square arrivals and opposing labelled winners.
Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Contacts.Prefix
public import TetrominoDeposition.Sh.Contacts.Switch
public import TetrominoDeposition.Sh.Contacts.Crossing

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Contacts

open Graphical

variable {n : Counts} {s r t : Time} {x y i j a z : ℤ} {A B : Sources}

/-- Moves and stays both earn one in anchor units. -/
lemma reward_full (cs : List ℤ) : reward 1 cs = cs.length := by
  unfold reward
  ring

lemma best_monge (hp : PathMaxima) (hn : good n) (hst : s ≤ t)
    (hij : i < j) (hxy : x < y) :
    best 1 n full s t j x + best 1 n full s t i y ≤
      best 1 n full s t i x + best 1 n full s t j y := by
  by_cases hx : best 1 n full s t j x = ⊥
  · rw [hx, WithBot.bot_add]
    exact bot_le
  by_cases hy : best 1 n full s t i y = ⊥
  · rw [hy, WithBot.add_bot]
    exact bot_le
  have H := ((hp 1 ⟨zero_le_one, le_rfl⟩).2 n hn full).2 s t hst
  obtain ⟨p, hpx⟩ := WithBot.ne_bot_iff_exists.mp hx
  obtain ⟨q, hqy⟩ := WithBot.ne_bot_iff_exists.mp hy
  obtain ⟨xs, ⟨u, hu⟩, rfl⟩ := ((((H x).2.2.1 j).2.1 p).mp hpx.symm).1
  obtain ⟨ys, ⟨v, hv⟩, rfl⟩ := ((((H y).2.2.1 i).2.1 q).mp hqy.symm).1
  obtain ⟨xs', ys', u', v', hu', hv', hlen⟩ := exchange_length hn.1 hxy hu hv hij.le
  have he : reward 1 xs + reward 1 ys = reward 1 xs' + reward 1 ys' := by
    simp only [reward_full]
    exact_mod_cast hlen.symm
  rw [← hpx, ← hqy, ← WithBot.coe_add, he, WithBot.coe_add]
  exact add_le_add (move_le_best hp hn hst ⟨⟨u', hu'⟩, rfl⟩)
    (move_le_best hp hn hst ⟨⟨v', hv'⟩, rfl⟩)

/-- Label order on all reached sites, for the actual square clock record. -/
lemma arrivalMonge (hp : PathMaxima) (hn : good n) (hst : s ≤ t) (hAB : Separated A B) :
    ArrivalMonge n t s A B :=
  arrivalMonge_of_best hAB fun _ _ _ _ hij hxy => best_monge hp hn hst hij hxy

lemma join_best (hc : CutLaw) (hn : good n) (hsr : s ≤ r) (hrt : r ≤ t) (i z x : ℤ) :
    best 1 n full s r i z + best 1 n full r t z x ≤ best 1 n full s t i x :=
  (hc 1 ⟨zero_le_one, le_rfl⟩ n hn full s r t hsr hrt i x).2.2 (mem_range_self z)

/-- The site of every split of a best prefix is an optimal cut site.
A ring at the splitting time belongs to the earlier piece. -/
lemma optimalCutSites_mem (hp : PathMaxima) (hc : CutLaw) (hn : good n)
    (hsr : s ≤ r) (hrt : r ≤ t) {p : ℤ × ℝ} (hx : p ∈ A)
    {l e : List ℤ} {d v : ℝ} (hl : moves 1 n full r p.1 (Ioc r t) l z d)
    (he : moves 1 n full s z (Ioc s r) e i v)
    (htop : arrivalScore n t s A i = ((v + d + p.2 : ℝ) : WithBot ℝ)) :
    z ∈ optimalCutSites n t r s A i := by
  refine le_antisymm ?_ (join_le_arrivalScore (join_best hc hn hsr hrt) A i z)
  rw [htop, add_assoc, WithBot.coe_add, WithBot.coe_add]
  exact add_le_add (move_le_best hp hn hsr he)
    ((add_le_add_left (move_le_best hp hn hrt hl) _).trans (offer_le_arrivalScore n t r z hx))

lemma opposite_disjoint (hc : CutLaw) (hn : good n) (hsr : s ≤ r) (hrt : r ≤ t)
    (hi : (priced n t s A B a i).1 ≠ ⊥)
    (hA : (priced n t s A B a i).2 ≤ (priced n t s A B a i).1)
    (hB : (priced n t s A B a j).1 < (priced n t s A B a j).2) :
    Disjoint (optimalCutSites n t r s A i) (optimalCutSites n t r s B j) :=
  optimalCutSites_disjoint (join_best hc hn hsr hrt) hi hA hB

end TetrominoDeposition.Sh.Contacts
