/-
Le Chen. T:sh-order. The two separate maxima at every cut. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Contacts.Prefix
public import TetrominoDeposition.Sh.Contacts.Switch

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Contacts

open Graphical

variable {n : Counts} {s t : Time} {A B : Sources}

/-- M for one list, before adding any price. Only nonempty lists are used. -/
def classBest (n : Counts) (t : Time) (A : Sources) : ℝ :=
  if h : A.toFinset.Nonempty then
    A.toFinset.sup' h fun z => continuation n t z.1 + z.2
  else 0

/-- Every cut gives the same optimum, with attainment. -/
lemma classBest_cut (hp : PathMaxima) (hs : ScoreMaxima) (hn : good n)
    (hst : s ≤ t) (hA : A ≠ []) :
    IsGreatest (range fun i => arrivalScore n t s A i + (continuation n s i : WithBot ℝ))
      (classBest n t A : WithBot ℝ) := by
  have ha := (List.toFinset_nonempty_iff A).mpr hA
  let f := fun z : ℤ × ℝ => continuation n t z.1 + z.2
  have top : classBest n t A = A.toFinset.sup' ha f := dite_eq_left ha
  have upper (i : ℤ) : arrivalScore n t s A i + (continuation n s i : WithBot ℝ) ≤
      (classBest n t A : WithBot ℝ) := by
    obtain ⟨z, hz, he⟩ := exists_offer_eq_arrivalScore n t s i hA
    rw [he, add_right_comm]
    refine (add_le_add_left ((continuation_cut hp hs hn hst z.1).2 (mem_range_self i)) _).trans ?_
    rw [← WithBot.coe_add, WithBot.coe_le_coe, top]
    exact Finset.le_sup' f (List.mem_toFinset.mpr hz)
  refine ⟨?_, by rintro _ ⟨i, rfl⟩; exact upper i⟩
  obtain ⟨z, hz, he⟩ := Finset.exists_mem_eq_sup' ha f
  obtain ⟨i, hi⟩ := (continuation_cut hp hs hn hst z.1).1
  refine ⟨i, le_antisymm (upper i) ?_⟩
  rw [top, he]
  dsimp only [f]
  rw [WithBot.coe_add, ← hi, add_right_comm]
  exact add_le_add_left (offer_le_arrivalScore n t s i (List.mem_toFinset.mp hz)) _

/-- Mᵃ on the whole record. The price is charged only to B. -/
def jointBest (n : Counts) (t : Time) (A B : Sources) (a : ℤ) : ℝ :=
  max (classBest n t A) (classBest n t B + a)

lemma total_eq_max (n : Counts) (t s : Time) (A B : Sources) (a i : ℤ) :
    total n t s A B a i =
      max (arrivalScore n t s A i + (continuation n s i : WithBot ℝ))
        (arrivalScore n t s B i + (continuation n s i : WithBot ℝ) + ((a : ℝ) : WithBot ℝ)) := by
  unfold total priced
  dsimp only
  rw [← max_add_add_right, add_right_comm (arrivalScore n t s B i)]
  rfl

lemma jointBest_cut (hp : PathMaxima) (hs : ScoreMaxima) (hn : good n)
    (hst : s ≤ t) (hA : A ≠ []) (hB : B ≠ []) (a : ℤ) :
    IsGreatest (range (total n t s A B a)) (jointBest n t A B a : WithBot ℝ) := by
  have L := classBest_cut hp hs hn hst hA
  have R := classBest_cut hp hs hn hst hB
  have upper (i : ℤ) : total n t s A B a i ≤ (jointBest n t A B a : WithBot ℝ) := by
    rw [total_eq_max]
    refine max_le ((L.2 (mem_range_self i)).trans (WithBot.coe_le_coe.mpr (le_max_left _ _)))
      ((add_le_add_left (R.2 (mem_range_self i)) _).trans ?_)
    rw [← WithBot.coe_add, WithBot.coe_le_coe]
    exact le_max_right _ _
  refine ⟨?_, by rintro _ ⟨i, rfl⟩; exact upper i⟩
  rcases le_total (classBest n t B + a) (classBest n t A) with h | h
  · obtain ⟨i, hi⟩ := L.1
    refine ⟨i, le_antisymm (upper i) ?_⟩
    rw [total_eq_max, jointBest, max_eq_left h, ← hi]
    exact le_max_left _ _
  · obtain ⟨i, hi⟩ := R.1
    refine ⟨i, le_antisymm (upper i) ?_⟩
    rw [total_eq_max, jointBest, max_eq_right h, WithBot.coe_add, ← hi]
    exact le_max_right _ _

end TetrominoDeposition.Sh.Contacts
