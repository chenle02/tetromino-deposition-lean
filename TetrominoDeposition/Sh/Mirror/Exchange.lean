/-
T:sh-order, P:sh-chord, K3. Crossing paths, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Mirror.Target
import TetrominoDeposition.Cell.TwoProfiles.Monge
import TetrominoDeposition.Cell.IncomingTilt
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Mirror

open Graphical Cell Landing

/-- Either order puts the two finite offers on the smaller side of Monge.
An unreachable target on the other side would make that sum bottom. -/
theorem flatExchange : FlatExchange := by
  intro n hn b t x y r z q p hq hp hf ho
  by_cases he : z = y
  · subst z
    exact ⟨q, hq, by simp⟩
  have hm : (↑q : WithBot ℤ) + ↑p ≤ passage n b 0 t x z + passage n b 0 t r y := by
    rw [← hq, ← hp]
    rcases ho with ⟨hzy, hxr⟩ | ⟨hyz, hrx⟩
    · exact TwoProfiles.passage_monge hn bot_le hxr (lt_of_le_of_ne hzy he)
    · rw [add_comm, add_comm (passage n b 0 t x z)]
      exact TwoProfiles.passage_monge hn bot_le hrx (lt_of_le_of_ne hyz (Ne.symm he))
  rw [← WithBot.coe_add] at hm
  have hne := ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le hm)
  rw [ne_eq, WithBot.add_eq_bot, not_or] at hne
  obtain ⟨k, hk, _⟩ := optimal_weight (s := 0) hn bot_le hne.1
  obtain ⟨l, hl, _⟩ := optimal_weight (s := 0) hn bot_le hne.2
  rw [hk, hl, ← WithBot.coe_add, WithBot.coe_le_coe] at hm
  have hub : (l : ℝ) ≤ flat n b t y := by
    rw [flat, ← affine_height hn]
    exact (tilted_incoming (s := 0) (t := t) (b := b) (y := y) hn bot_le 0).2 ⟨r, l, hl, by simp⟩
  have hr : (q : ℝ) + p ≤ k + (l : ℝ) := by exact_mod_cast hm
  exact ⟨k, hk, by linarith⟩

end TetrominoDeposition.Sh.Mirror
