/-
Le Chen. Concatenation and the lower speed estimate on the integer line. Book, Chapter 4.
-/module

public import TetrominoDeposition.Cell.ScoreLeg

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {b : Marks} {s t r a : Time} {v w : Window} {side : EndFixed}
  {x y z i j q k : ℤ} {u p : ℝ}

lemma leg_bound (hn : good n) (hd : exactDepth n)
    (hl : leg n b v.val.1 v.val.2 (side.start z i) (side.finish z i) u p) :
    p ≤ (scores n b z v side u).1 := by
  obtain ⟨q,hq,rfl⟩ := hl
  obtain ⟨k,hk,_⟩ := optimal_weight hn v.property
    (ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le hq))
  have hc : (i,k) ∈ choices n b z v side := hk
  rw [hk,WithBot.coe_le_coe] at hq
  refine le_trans ?_ ((score_is_max hn hd).2 (mem_image_of_mem _ hc))
  rw [offset_tilt]
  exact add_le_add_left (Int.cast_le.mpr hq) _

lemma leg.to_output (hl : leg n b v.val.1 v.val.2 x y u p) (hn : good n) (hd : exactDepth n) :
    p ≤ (scores n b y v .output u).1 :=
  leg_bound (i := x-y) hn hd (by simpa [EndFixed.start,EndFixed.finish])

lemma leg.to_input (hl : leg n b v.val.1 v.val.2 x y u p) (hn : good n) (hd : exactDepth n) :
    p ≤ (scores n b x v .input u).1 :=
  leg_bound (i := y-x) hn hd (by simpa [EndFixed.start,EndFixed.finish])

lemma score_time_mono (hn : good n) (hd : exactDepth n) (b : Marks) (side : EndFixed)
    (z : ℤ) (u : ℝ) :
    Monotone (fun t => (scores n b z (initialWindow t) side u).1) := by
  intro s t hst
  have h := winning_leg hn hd b (initialWindow s) z side u
  have he := leg.join hn (bot_le : (0:Time) ≤ s) hst h (leg.stay hn hst)
  rw [add_zero] at he
  cases side
  · exact leg.to_output (v := initialWindow t) he hn hd
  · exact leg.to_input (v := initialWindow t) he hn hd

end TetrominoDeposition.Cell
