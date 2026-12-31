/-
Le Chen. T:sh-order. Recover both maximizing labelled prefixes. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Contacts.KeyDisjoint
public import TetrominoDeposition.Sh.Contacts.Price

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Contacts

open Graphical Shells
open Anchor (pre path pay used)

variable {n : Counts} {s t : Time} {A B : Sources} {a i : ℤ} {d : ℝ}

/-- An arbitrary finite list may contain repeated sites and repeated offers.
Pick one maximizing offer, then a maximizing history for that offer. -/
lemma exists_topPrefix (hn : good n) (hst : s ≤ t) (hA : A ≠ [])
    (hi : arrivalScore n t s A i ≠ ⊥) :
    ∃ p, topPrefix n t s A p ∧ p.finish = i := by
  obtain ⟨z,hz,he⟩ := exists_offer_eq_arrivalScore n t s i hA
  have hb : best 1 n full s t i z.1 ≠ ⊥ := by
    intro hb
    apply hi
    rw [he,hb,WithBot.bot_add]
  obtain ⟨v,hv,cs,hcs⟩ := optimal hn hst hb
  obtain ⟨p,hq,hstart,hfin,_,hpay⟩ := (Anchor.moves_iff hn hst).mp hcs
  refine ⟨p,⟨hq,z,hz,hstart,?_⟩,hfin⟩
  rw [hfin,he,hv,hpay,WithBot.coe_add]

/-- A reached tie belongs to the left list. -/
lemma topPrefix_left (hn : good n) (hst : s ≤ t) (hA : A ≠ [])
    (hi : (priced n t s A B a i).1 ≠ ⊥)
    (hl : (priced n t s A B a i).2 ≤ (priced n t s A B a i).1)
    (hd : (d : WithBot ℝ) ≤ total n t s A B a i) :
    ∃ p, topPrefix n t s A p ∧ p.finish = i ∧
      ∃ z ∈ A, p.start = z.1 ∧ d ≤ pay p + continuation n s p.finish + z.2 := by
  obtain ⟨p,hp,hfin⟩ := exists_topPrefix hn hst hA (i := i) hi
  subst i
  obtain ⟨z,hz,hstart,he⟩ := hp.2
  refine ⟨p,hp,rfl,z,hz,hstart,?_⟩
  unfold total at hd
  dsimp only at hd
  rw [max_eq_left hl] at hd
  change (d : WithBot ℝ) ≤ arrivalScore n t s A p.finish +
    (continuation n s p.finish : WithBot ℝ) at hd
  rw [he,← WithBot.coe_add,WithBot.coe_le_coe] at hd
  exact hd.trans_eq (add_right_comm _ _ _)

/-- Only a strict win belongs to the right list, and the price is paid once. -/
lemma topPrefix_right (hn : good n) (hst : s ≤ t) (hB : B ≠ [])
    (hr : (priced n t s A B a i).1 < (priced n t s A B a i).2)
    (hd : (d : WithBot ℝ) ≤ total n t s A B a i) :
    ∃ p, topPrefix n t s B p ∧ p.finish = i ∧
      ∃ z ∈ B, p.start = z.1 ∧ d ≤ pay p + continuation n s p.finish + z.2 + a := by
  have hi : arrivalScore n t s B i ≠ ⊥ := by
    intro h
    have e : (priced n t s A B a i).2 = ⊥ := by
      change arrivalScore n t s B i + ((a : ℝ) : WithBot ℝ) = ⊥
      rw [h,WithBot.bot_add]
    exact hr.not_ge (e.trans_le bot_le)
  obtain ⟨p,hp,hfin⟩ := exists_topPrefix hn hst hB hi
  subst i
  obtain ⟨z,hz,hstart,he⟩ := hp.2
  refine ⟨p,hp,rfl,z,hz,hstart,?_⟩
  unfold total at hd
  dsimp only at hd
  rw [max_eq_right hr.le] at hd
  change (d : WithBot ℝ) ≤ arrivalScore n t s B p.finish + ((a : ℝ) : WithBot ℝ) +
    (continuation n s p.finish : WithBot ℝ) at hd
  rw [he,← WithBot.coe_add,← WithBot.coe_add,WithBot.coe_le_coe] at hd
  exact hd.trans_eq (by ac_rfl)

/-- Opposite colours need not be adjacent, and the witness for B may
have been listed first. In either order the recovered key sets are disjoint. -/
lemma Both.disjoint_prefixes (e : Both n t s A B a d) (hp : PathMaxima) (hc : CutLaw)
    (hn : good n) (hst : s ≤ t) (hAB : Separated A B) :
    ∃ p q : History, topPrefix n t s A p ∧ topPrefix n t s B q ∧
      Disjoint (used n p) (used n q) ∧
      (∃ z ∈ A, p.start = z.1 ∧ d ≤ pay p + continuation n s p.finish + z.2) ∧
      (∃ z ∈ B, q.start = z.1 ∧ d ≤ pay q + continuation n s q.finish + z.2 + a) := by
  obtain ⟨i,j,hni,hl,hr,hi,hj⟩ : ∃ i j : ℤ,
      (priced n t s A B a i).1 ≠ ⊥ ∧
      (priced n t s A B a i).2 ≤ (priced n t s A B a i).1 ∧
      (priced n t s A B a j).1 < (priced n t s A B a j).2 ∧
      (d : WithBot ℝ) ≤ total n t s A B a i ∧ (d : WithBot ℝ) ≤ total n t s A B a j := by
    obtain ⟨i,j,hcol,hi,hj⟩ := e
    rcases hcol with ⟨hni,hl,hr⟩ | ⟨hnj,hl,hr⟩
    · exact ⟨i,j,hni,hl,hr,hi,hj⟩
    · exact ⟨j,i,hnj,hl,hr,hj,hi⟩
  obtain ⟨p,hp',hpi,hz⟩ := topPrefix_left hn hst hAB.1 hni hl hi
  obtain ⟨q,hq,hqj,hw⟩ := topPrefix_right hn hst hAB.2.1 hr hj
  subst i
  subst j
  exact ⟨p,q,hp',hq,disjoint_keys hp hc hn hst hp' hq hni hl hr,hz,hw⟩

end TetrominoDeposition.Sh.Contacts
