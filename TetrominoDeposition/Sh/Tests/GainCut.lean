/-
Le Chen. Square gain rate, Chapter 20. Follow a flat winner to its input and join the
independent free path at that site. Cf. Cell/PowerRateGains.lean.
-/
module

public import TetrominoDeposition.Sh.Tests.Paths
public import TetrominoDeposition.Sh.AnchorTarget
public import TetrominoDeposition.Sh.Anchor.Agreement
public import TetrominoDeposition.Cell.PowerRateGains
import TetrominoDeposition.Graphical.Selection

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.AnchorTest

open Graphical
open Cell (Window initialWindow moveWindow)

universe u

variable {n : Counts} {s t : Time} {i : ℤ}

/-- A path of paid stays gives a Poisson lower bound. -/
lemma stay_score (hn : good n) (t : Time) (i : ℤ) :
    (n i t : ℝ) ≤ free n t i := by
  have ha (j : ℕ) (hj : j < n i t) : arrival n i t j ∈ Ioc 0 t :=
    ⟨(arrival_spec hn.1 hj).1.1,arrival_horizon _ _ _ _⟩
  obtain ⟨cs,q,hq,hpos⟩ := Cell.anchor_count_route hn.1
    (flow_answer reads_raise hn (Cell.marks full) 0 0 t i) le_rfl ha
  have hlen := hpos.trans (Cell.cell_size hq).2.2
  obtain ⟨p,hp,hi,_,_,he⟩ := (Anchor.moves_iff hn bot_le).mp
    (show moves 1 n full 0 i (Ioc 0 t) cs i (cs.length : ℝ) from
      ⟨⟨q,hq⟩,by simp [reward]⟩)
  exact le_trans (show (n i t : ℝ) ≤ cs.length by exact_mod_cast hlen)
    ((flat_max Anchor.pathAgreement pathMaxima scoreMaxima hn bot_le i).2 ⟨p,hp,hi,he.symm⟩)

/-- Measurable tie breaking on the offset field. A malformed record
with no successful site gets a default. -/
lemma choose_input (w : Window) :
    ∃ F : AnchorField → ℤ, Measurable F ∧
    ∀ X : AnchorField, (∃ i, (X 0 w).1 i = (X 0 w).2 .output 0) →
      (X 0 w).1 (F X) = (X 0 w).2 .output 0 := by
  classical
  obtain ⟨f,hf⟩ := exists_surjective_nat ℤ
  let A (X : AnchorField) (i : ℤ) := (X 0 w).1 i = (X 0 w).2 .output 0
  have m (i : ℤ) : MeasurableSet {X | A X i} :=
    measurableSet_eq_fun (by fun_prop) (by fun_prop)
  let p (X : AnchorField) (k : ℕ) := A X (f k) ∨ ¬ ∃ i, A X i
  have ex (X : AnchorField) : ∃ k, p X k := by
    by_cases h : ∃ i, A X i
    · obtain ⟨i,hi⟩ := h
      obtain ⟨k,rfl⟩ := hf i
      exact ⟨k,.inl hi⟩
    exact ⟨0,.inr h⟩
  have mm : Measurable (fun X => Nat.find (ex X)) :=
    measurable_find ex fun k => (m (f k)).union (test_exists m).compl
  exact ⟨fun X => f (Nat.find (ex X)),(measurable_of_countable f).comp mm,
    fun X h => (Nat.find_spec (ex X)).resolve_right (not_not.mpr h)⟩

lemma picked_cut (hn : good n) (hd : Cell.exactDepth n) (hst : s ≤ t)
    (F : AnchorField → ℤ)
    (hf : ∀ X : AnchorField, (∃ i, (X 0 ⟨(s,t),hst⟩).1 i = (X 0 ⟨(s,t),hst⟩).2 .output 0) →
      (X 0 ⟨(s,t),hst⟩).1 (F X) = (X 0 ⟨(s,t),hst⟩).2 .output 0) :
    score 1 n full 0 ⟨(s,t),hst⟩ .output 0 + free n s (F (anchorField 1 n)) ≤
      free n t 0 := by
  let w : Window := ⟨(s,t),hst⟩
  let X := anchorField 1 n
  have hmax := (scoreMaxima 1 ⟨zero_le_one,le_rfl⟩ n hn full 0 w 0).2 hd .output
  obtain ⟨i,a,ha,he⟩ := hmax.1.1
  simp only [Cell.EndFixed.start,Cell.EndFixed.finish,zero_mul,add_zero] at ha he
  have hp := hf X ⟨i,by
    change (best 1 n full s t (0+i) 0).unbotD (-1) = score 1 n full 0 w .output 0
    rw [ha,WithBot.unbotD_coe,he]⟩
  change (best 1 n full s t (0+F X) 0).unbotD (-1) = score 1 n full 0 w .output 0 at hp
  rw [zero_add] at hp
  have hb : best 1 n full s t (F X) 0 = ↑(score 1 n full 0 w .output 0) := by
    cases hy : best 1 n full s t (F X) 0 with
    | bot =>
      rw [hy,WithBot.unbotD_bot] at hp
      linarith [hmax.2.1]
    | coe a =>
      rw [hy,WithBot.unbotD_coe] at hp
      rw [hp]
  obtain ⟨cs,hcs⟩ := ((best_coe hn hst).mp hb).1
  obtain ⟨p,hh,h0,hx,_,hv⟩ := (Anchor.moves_iff hn hst).mp hcs
  have h := pay_add_free_le Anchor.pathAgreement pathMaxima scoreMaxima hn hh
  rw [hv,hx,h0] at h
  exact h

end TetrominoDeposition.Sh.AnchorTest
