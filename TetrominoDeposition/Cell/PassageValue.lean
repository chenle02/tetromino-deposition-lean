/-
Le Chen. Book, Chapter 4, fixing either end of a path. Path and flow conventions from
Graphical.Target.
-/
module

public import TetrominoDeposition.Cell.PassageTarget
public import TetrominoDeposition.Graphical.Paths
public import Mathlib.Order.ConditionallyCompleteLattice.Finset

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {b : Marks} {s r t : Time} {w : Set Time}
  {x y z q a d : ℤ} {cs l e : List ℤ}

lemma weights_finite (hn : good n) (hst : s ≤ t) :
    (weightsAt n b s t x y).Finite := by
  apply (((path_formula hn b s t hst y).1).image fun p => p.2.2).subset
  rintro q ⟨cs,h⟩
  exact ⟨(cs,x,q),h,rfl⟩

lemma passage_bot :
    passage n b s t x y = ⊥ ↔ weightsAt n b s t x y = ∅ := by
  unfold passage
  split
  · next h => simp [h.ne_empty]
  · next h => simp [not_nonempty_iff_eq_empty.mp h]

lemma passage_coe (hn : good n) (hst : s ≤ t) :
    passage n b s t x y = ↑q ↔ IsGreatest (weightsAt n b s t x y) q := by
  unfold passage
  constructor
  · split
    · next h =>
      intro he
      rw [← WithBot.coe_inj.mp he]
      exact h.isGreatest_csSup (weights_finite hn hst)
    · simp
  · intro h
    rw [ite_eq_left (show (weightsAt n b s t x y).Nonempty from ⟨q,h.1⟩), h.csSup_eq]

lemma optimal_weight (hn : good n) (hst : s ≤ t) (h : passage n b s t x y ≠ ⊥) :
    ∃ q : ℤ, passage n b s t x y = ↑q ∧ q ∈ weightsAt n b s t x y := by
  obtain ⟨q,eq⟩ := WithBot.ne_bot_iff_exists.mp h
  exact ⟨q,eq.symm,((passage_coe hn hst).mp eq.symm).1⟩

lemma best_weight (hn : good n) (hst : s ≤ t) (hq : q ∈ weightsAt n b s t x y) :
    (q : WithBot ℤ) ≤ passage n b s t x y := by
  unfold passage
  have h : (weightsAt n b s t x y).Nonempty := ⟨q,hq⟩
  rw [ite_eq_left h,WithBot.coe_le_coe]
  exact (h.isGreatest_csSup (weights_finite hn hst)).2 hq

lemma starts_finite (hn : good n) (hst : s ≤ t) :
    {x | passage n b s t x y ≠ ⊥}.Finite := by
  apply (((path_formula hn b s t hst y).1).image fun p => p.2.1).subset
  intro x hx
  obtain ⟨q,_,cs,h⟩ := optimal_weight hn hst hx
  exact ⟨(cs,x,q),h,rfl⟩

end TetrominoDeposition.Cell
