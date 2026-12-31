/-
Le Chen. T:sh-order. The last R units of age can use the same marked-time
estimate as successes, with no change of field. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Contacts.Charge

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Contacts

open Graphical

variable {n : Counts} {s t : Time} {A B : Sources} {a : ℤ} {L : ℕ} {h X R : ℝ}

/-- At a cut with at most R time left, the two original labels already
qualify at integer allowance L. Every other qualifying cut is positive. -/
lemma Contact.end_mark (e : Contact n t s A B a h) (hp : PathMaxima) (hs : ScoreMaxima)
    (hn : good n) (hA : A ≠ []) (hB : B ≠ []) (hs0 : 0 < s) (hst : s ≤ t)
    (hsR : (s : ℝ) ≤ R) (hL : h ≤ L) :
    (s : ℝ) ∈ chargedCuts n t A B a L R := by
  refine ⟨L, Int.natCast_nonneg L, le_rfl, ?_⟩
  unfold markedCuts
  refine Cell.LastAge.mem_marked ?_ (fun _ hu => (sub_nonpos.mpr hsR).trans hu.1.1.le)
  refine ⟨⟨NNReal.coe_pos.mpr hs0, NNReal.coe_le_coe.mpr hst⟩, ?_⟩
  rw [Real.toNNReal_coe, Int.cast_natCast]
  exact ((e.mono hL).both hp hs hn hst hA hB)

/-- The identity replacement costs one extra charge, also when k = 0. -/
lemma weight_end_le_charge (hp : PathMaxima) (hs : ScoreMaxima) (hn : good n)
    (hA : A ≠ []) (hB : B ≠ []) (hs0 : 0 < s) (hst : s ≤ t)
    (hsR : (s : ℝ) ≤ R) (hL : h ≤ L) (hX : h ≤ X) (a : ℤ) (k : ℕ) :
    weight n t A B a h k s ≤ charge n t A B a L R k X s := by
  unfold weight charge
  by_cases e : Contact n t s A B a h
  · rw [indicator_of_mem e, indicator_of_mem (e.end_mark hp hs hn hA hB hs0 hst hsR hL)]
    exact pow_le_pow_left₀ bot_le
      ((earlier_le n t s A B h).trans (contactTime_mono n t A B hX)) k
  · rw [indicator_of_notMem e]
    exact bot_le

end TetrominoDeposition.Sh.Contacts
