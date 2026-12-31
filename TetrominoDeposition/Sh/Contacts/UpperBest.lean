/-
Le Chen. Cost at every source and gain at the adjacent switch. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Contacts.Price
public import TetrominoDeposition.Sh.Contacts.Redraw

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Contacts

open Graphical

variable {n m : Counts} {s t : Time} {A B : Sources} {a : ℤ} {h d : ℝ}

lemma offer_le_classBest (m : Counts) (t : Time) {x : ℤ × ℝ} (hx : x ∈ A) :
    continuation m t x.1 + x.2 ≤ classBest m t A := by
  have ha : A.toFinset.Nonempty := ⟨x,List.mem_toFinset.mpr hx⟩
  let f := fun z : ℤ × ℝ => continuation m t z.1 + z.2
  have top : classBest m t A = A.toFinset.sup' ha f := dite_eq_left ha
  rw [top]
  exact Finset.le_sup' f (List.mem_toFinset.mpr hx)

lemma left_le_jointBest (m : Counts) (t : Time) (B : Sources) (a : ℤ)
    {x : ℤ × ℝ} (hx : x ∈ A) :
    continuation m t x.1 + x.2 ≤ jointBest m t A B a :=
  (offer_le_classBest m t hx).trans (le_max_left _ _)

lemma right_le_jointBest (m : Counts) (t : Time) (A : Sources) (a : ℤ)
    {x : ℤ × ℝ} (hx : x ∈ B) :
    continuation m t x.1 + x.2 + a ≤ jointBest m t A B a :=
  (add_le_add_left (offer_le_classBest m t hx) (a : ℝ)).trans (le_max_right _ _)

/-- Taking the two separate maxima keeps the same allowance d. -/
lemma jointBest_le (hAB : Separated A B)
    (hd : ∀ i, continuation n t i ≤ continuation m t i + d) (a : ℤ) :
    jointBest n t A B a ≤ jointBest m t A B a + d := by
  have upper (C : Sources) (hC : C ≠ []) : classBest n t C ≤ classBest m t C + d := by
    have hc := (List.toFinset_nonempty_iff C).mpr hC
    let f := fun z : ℤ × ℝ => continuation n t z.1 + z.2
    have top : classBest n t C = C.toFinset.sup' hc f := dite_eq_left hc
    obtain ⟨x,hx,he⟩ := Finset.exists_mem_eq_sup' hc f
    rw [top, he]
    dsimp only [f]
    linarith only [hd x.1, offer_le_classBest m t (List.mem_toFinset.mp hx)]
  unfold jointBest
  refine max_le ?_ ?_
  · exact (upper A hAB.1).trans (add_le_add_left (le_max_left _ _) d)
  · linarith only [upper B hAB.2.1, le_max_right (classBest m t A) (classBest m t B + a)]

/-- Both sites of the same contact meet the threshold from the global maximum. -/
lemma Contact.adjacent (e : Contact n t s A B a h) (hp : PathMaxima) (hs : ScoreMaxima)
    (hn : good n) (hst : s ≤ t) (hA : A ≠ []) (hB : B ≠ []) :
    ∃ i : ℤ, opposite (priced n t s A B a i) (priced n t s A B a (i+1)) ∧
      ((jointBest n t A B a - h : ℝ) : WithBot ℝ) ≤ total n t s A B a i ∧
      ((jointBest n t A B a - h : ℝ) : WithBot ℝ) ≤ total n t s A B a (i+1) := by
  obtain ⟨i,hi,hv⟩ := e
  obtain ⟨k,hk⟩ := (jointBest_cut hp hs hn hst hA hB a).1
  have lower (j : ℤ) (hj : total n t s A B a k ≤ total n t s A B a j + (h : WithBot ℝ)) :
      ((jointBest n t A B a - h : ℝ) : WithBot ℝ) ≤ total n t s A B a j := by
    rw [hk] at hj
    apply (WithBot.add_le_add_iff_right (WithBot.coe_ne_bot (a := h))).mp
    rwa [← WithBot.coe_add, sub_add_cancel]
  exact ⟨i,hi,lower i (hv k).1,lower _ (hv k).2⟩

/-- A gain of h + d in the two continuations pays the original tolerance
and raises the qualifying level by d. The price and both labels are fixed. -/
lemma SamePrefix.both_raise (e : SamePrefix n m s t) {i : ℤ} {M : ℝ}
    (hop : opposite (priced n t s A B a i) (priced n t s A B a (i+1)))
    (hi : ((M-h : ℝ) : WithBot ℝ) ≤ total n t s A B a i)
    (hj : ((M-h : ℝ) : WithBot ℝ) ≤ total n t s A B a (i+1))
    (ui : continuation n s i + (h+d) ≤ continuation m s i)
    (uj : continuation n s (i+1) + (h+d) ≤ continuation m s (i+1)) :
    Both m t s A B a (M+d) := by
  have step (z : ℤ) (hz : ((M-h : ℝ) : WithBot ℝ) ≤ total n t s A B a z)
      (uz : continuation n s z + (h+d) ≤ continuation m s z) :
      ((M+d : ℝ) : WithBot ℝ) ≤ total m t s A B a z := by
    have gain : total n t s A B a z + ((h+d : ℝ) : WithBot ℝ) ≤ total m t s A B a z := by
      unfold total
      rw [e.priced_eq]
      dsimp only
      rw [add_assoc, ← WithBot.coe_add]
      exact add_le_add_right (WithBot.coe_le_coe.mpr uz) _
    rw [show M+d = M-h+(h+d) by ring, WithBot.coe_add]
    exact (add_le_add_left hz ((h+d : ℝ) : WithBot ℝ)).trans gain
  rw [e.priced_eq] at hop
  exact ⟨i,i+1,hop,step i hi ui,step _ hj uj⟩

end TetrominoDeposition.Sh.Contacts
