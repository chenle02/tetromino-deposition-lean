/-
Le Chen. T:sh-order. The common price interval for contacts and marks. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Contacts.Maxima

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Contacts

open Graphical

variable {n : Counts} {s t : Time} {A B : Sources} {a : ℤ} {h d : ℝ}

/-- Two best labelled prefixes of opposite colours can both reach level d.
Unlike a contact, this does not require adjacent sites. -/
def Both (n : Counts) (t s : Time) (A B : Sources) (a : ℤ) (d : ℝ) : Prop :=
  let p := priced n t s A B a
  let V := total n t s A B a
  ∃ i j : ℤ, opposite (p i) (p j) ∧ (d : WithBot ℝ) ≤ V i ∧ (d : WithBot ℝ) ≤ V j

lemma Both.mono {d' : ℝ} (h : Both n t s A B a d) (hle : d' ≤ d) :
    Both n t s A B a d' := by
  obtain ⟨i, j, hcol, hi, hj⟩ := h
  exact ⟨i, j, hcol, (WithBot.coe_le_coe.mpr hle).trans hi,
    (WithBot.coe_le_coe.mpr hle).trans hj⟩

lemma Contact.both (e : Contact n t s A B a h) (hp : PathMaxima) (hs : ScoreMaxima)
    (hn : good n) (hst : s ≤ t) (hA : A ≠ []) (hB : B ≠ []) :
    Both n t s A B a (jointBest n t A B a - h) := by
  obtain ⟨i, hi, hv⟩ := e
  obtain ⟨k, hk⟩ := (jointBest_cut hp hs hn hst hA hB a).1
  have aux (j : ℤ) (hjk : total n t s A B a k ≤ total n t s A B a j + (h : WithBot ℝ)) :
      ((jointBest n t A B a - h : ℝ) : WithBot ℝ) ≤ total n t s A B a j := by
    rw [hk] at hjk
    apply (WithBot.add_le_add_iff_right (WithBot.coe_ne_bot (a := h))).mp
    rwa [← WithBot.coe_add, sub_add_cancel]
  exact ⟨i, i + 1, hi, aux i (hv k).1, aux _ (hv k).2⟩

/-- Each qualifying site bounds d by its own class maximum. This
argument works in either colour order and also at a tie for A. -/
lemma Both.le_classes (e : Both n t s A B a d) (hp : PathMaxima) (hs : ScoreMaxima)
    (hn : good n) (hst : s ≤ t) (hA : A ≠ []) (hB : B ≠ []) :
    d ≤ classBest n t A ∧ d ≤ classBest n t B + a := by
  have left (i : ℤ) (hi : (d : WithBot ℝ) ≤ total n t s A B a i)
      (hl : (priced n t s A B a i).2 ≤ (priced n t s A B a i).1) :
      d ≤ classBest n t A := by
    unfold total at hi
    dsimp only at hi
    rw [max_eq_left hl] at hi
    exact WithBot.coe_le_coe.mp (hi.trans ((classBest_cut hp hs hn hst hA).2 (mem_range_self i)))
  have right (j : ℤ) (hj : (d : WithBot ℝ) ≤ total n t s A B a j)
      (hr : (priced n t s A B a j).1 < (priced n t s A B a j).2) :
      d ≤ classBest n t B + a := by
    unfold total at hj
    dsimp only at hj
    rw [max_eq_right hr.le] at hj
    simp only [priced, add_right_comm (arrivalScore n t s B j) ((a : ℝ) : WithBot ℝ)] at hj
    apply WithBot.coe_le_coe.mp
    rw [WithBot.coe_add]
    exact hj.trans (add_le_add_left ((classBest_cut hp hs hn hst hB).2 (mem_range_self j)) _)
  obtain ⟨i, j, hcol, hi, hj⟩ := e
  rcases hcol with ⟨-, hl, hr⟩ | ⟨-, hl, hr⟩
  · exact ⟨left i hi hl, right j hj hr⟩
  · exact ⟨left j hj hl, right i hi hr⟩

lemma Both.price (e : Both n t s A B a (jointBest n t A B a - h))
    (hp : PathMaxima) (hs : ScoreMaxima) (hn : good n) (hst : s ≤ t)
    (hA : A ≠ []) (hB : B ≠ []) :
    |(a : ℝ) - (classBest n t A - classBest n t B)| ≤ h := by
  obtain ⟨ha, hb⟩ := e.le_classes hp hs hn hst hA hB
  unfold jointBest at ha hb
  rw [abs_le]
  constructor
  · linarith only [hb, le_max_left (classBest n t A) (classBest n t B + a)]
  · linarith only [ha, le_max_right (classBest n t A) (classBest n t B + a)]

lemma Contact.price (e : Contact n t s A B a h) (hp : PathMaxima) (hs : ScoreMaxima)
    (hn : good n) (hst : s ≤ t) (hA : A ≠ []) (hB : B ≠ []) :
    |(a : ℝ) - (classBest n t A - classBest n t B)| ≤ h :=
  (e.both hp hs hn hst hA hB).price hp hs hn hst hA hB

end TetrominoDeposition.Sh.Contacts
