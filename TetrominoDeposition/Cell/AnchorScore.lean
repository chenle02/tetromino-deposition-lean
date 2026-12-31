/-
Le Chen. Concatenation and the lower speed estimate on the integer line. Book, Chapter 4.
-/module

public import TetrominoDeposition.Cell.AnchorStay

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {b : Marks} {s t r a : Time} {v w : Window} {side : EndFixed}
  {x y z i j q k : ℤ} {u p : ℝ}

lemma anchor_leg (hn : good n) (b : Marks) (z : ℤ) (t : Time) (u : ℝ) :
    leg n b 0 t z z u (n z t) := by
  have ha (j : ℕ) (hj : j < n z t) : arrival n z t j ∈ Ioc 0 t :=
    ⟨(arrival_spec hn.1 hj).1.1,arrival_horizon _ _ _ _⟩
  obtain ⟨cs,q,hq,hpos⟩ := anchor_count_route hn.1
    (flow_answer reads_raise hn b 0 0 t z) le_rfl ha
  exact ⟨(n z t : ℤ),(WithBot.coe_le_coe.mpr hpos).trans
    (best_weight hn bot_le ⟨cs,hq⟩),by simp⟩

lemma anchor_score (hn : good n) (hd : exactDepth n) (b : Marks)
    (side : EndFixed) (z : ℤ) (t : Time) (u : ℝ) :
    (n z t : ℝ) ≤ lineScore n b z (initialWindow t) side u := by
  have hl := anchor_leg hn b z t u
  cases side
  · exact leg.to_output (v := initialWindow t) hl hn hd
  · exact leg.to_input (v := initialWindow t) hl hn hd

end TetrominoDeposition.Cell
