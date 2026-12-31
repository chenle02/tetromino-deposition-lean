/-
Le Chen. The last tracking phase and the connection to a prescribed site. Book, Chapter 14.
Physical units, fixed positive fraction.
-/
module

public import TetrominoDeposition.Cell.LinkComplete

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Chord

theorem velocityRun : VelocityRun.{v} := by
  intro α ha Ω _ P _ N M hc v b V q hb hb' hV hv hq
  let g := ((α:ℝ)-b)/2
  have hg : 0 < g := by unfold g; linarith
  have hθ := tp_small (by norm_num : (-4:ℝ) < 0) 1 (by norm_num : (0:ℝ) < 1/13)
  filter_upwards [eventually_ge_atTop (1:ℝ),log_below_tp,hθ,
    tp_small (by norm_num : (-4:ℝ) < 0) 4 hb,
    tp_small (by norm_num : (-1:ℝ) < 0) 48 hg,
    tp_absorb (by norm_num : (411:ℝ) < 420) 2,
    tp_absorb (by norm_num : (409:ℝ) < 411) 12,
    tp_grows (by norm_num : (0:ℝ) < 420) 2,
    tp_shrink (by norm_num : (407:ℝ) < 420) 4 hg,
    tp_absorb (by norm_num : (416:ℝ) < 430) 4,
    tp_absorb (by norm_num : (420:ℝ) < 430) (2*v 0),
    tp_absorb (by norm_num : (5:ℝ) < 1000) 11,
    link_tail hc ha hV hq] with T ht hlog hu hθb hg' hh hk h₁ h₂ h₃ h₄ h₅ hf
  intro t hl hs x y hx F
  refine ⟨missed_meas hc _ _ _ _,?_⟩
  have hl' : tp T 420 ≤ (t:ℝ) := by
    rw [tp,show (420:ℝ)/1000 = 42/100 by norm_num]
    exact hl
  have h := complete_link hc ha hV hg (by unfold g; ring : b+2*g = (α:ℝ)) hv hq
    ht hlog (by simpa using hu) hθb hg' hh hk h₁ h₂ h₃ h₄ h₅ hf hl' hs hx
  rw [show tp T 430 = T^((43:ℝ)/100) by unfold tp; norm_num] at h
  exact h

end TetrominoDeposition.Cell
