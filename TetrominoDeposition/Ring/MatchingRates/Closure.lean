/-
Le Chen. Both limiting variance rates at a supplied match. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.MatchingRates.Speed
public import TetrominoDeposition.Ring.MatchingRates.Late
public import TetrominoDeposition.Ring.MatchingRates.Subtract
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring

open MatchingRates

/-- Choose the tolerance and both comparison constants before L.
The same σ₂ occurs in the test limit and both conclusions. -/
theorem matchingRates.{u} : MatchingRates.{u} := by
  intro α _ B c C hc hC
  obtain ⟨A, hA, speedBound⟩ := speed.{u}
  refine ⟨Real.sqrt (c/2) / A, c/2, C, by positivity, by positivity,
    (half_le_self hc.le).trans hC, ?_⟩
  intro L _ hL μ l γ T σ₂ hT _ he Ω _ P _ Z hz J _ H lim tab
  have hl : 0 < l := Nat.cast_pos.mpr (NeZero.pos L)
  have ht := zero_lt_one.trans_le hT
  have hv := speedBound α L (by omega) Ω P Z hz
  exact subtract hl ht hc (late ht lim tab) (count_small hl ht hc hA hv he)

end TetrominoDeposition.Ring
