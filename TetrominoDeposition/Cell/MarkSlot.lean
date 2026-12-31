/-
Le Chen. Reading candidate marks in each stream's own launch order. For the fixed-fraction
meeting argument, Chapter 13.
-/
module

public import TetrominoDeposition.Cell.ProposalTarget
public import TetrominoDeposition.Cell.CandidateMasks

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {K : Bits} {i : ℤ} {t : Time} {e : Bool} {k j : ℕ}

lemma tally_count (e : Bool) (b : ℕ → Bool) (j : ℕ) :
    tally e b j = Nat.count (fun l => b l = e) j := by
  induction j with
  | zero => cases e <;> simp [tally,pick,splitCount,hits]
  | succ j ih => rw [tally_step,Nat.count_succ,ih]

lemma slot_tally (h : K (i,j) = e) :
    originalSlot K e i (tally e (fun l => K (i,l)) j) = j := by
  rw [originalSlot,tally_count]
  exact Nat.nth_count (p:=fun l => K (i,l) = e) h

lemma slot_iff_of_ne (hj : j ≠ 0) :
    originalSlot K e i k = j ↔ K (i,j) = e ∧ tally e (fun l => K (i,l)) j = k := by
  constructor
  · rintro rfl
    unfold originalSlot at *
    rw [tally_count]
    exact ⟨Nat.nth_mem_of_ne_zero hj,Nat.count_nth (Nat.lt_card_toFinset_of_nth_ne_zero hj)⟩
  · rintro ⟨h,rfl⟩
    exact slot_tally h

lemma slot_of_launch (hn : good n) (K : Bits) (e : Bool)
    (hr : ring (portion e n K) i t) :
    originalSlot K e i (leftLim (portion e n K i) t) = leftLim (candidates n i) t := by
  have hm := (candidates_good hn).1
  rw [portion,stream_left hm K e hr.1]
  exact slot_tally ((stream_ring hm K e).mp hr).2

end TetrominoDeposition.Cell
