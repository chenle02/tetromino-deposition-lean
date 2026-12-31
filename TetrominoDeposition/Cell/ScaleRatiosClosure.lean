/-
Le Chen. The score envelope, both scales and truncated moments. Book, Chapter 14. Physical
units at fixed positive α.
-/
module

public import TetrominoDeposition.Cell.TimeRatios
public import TetrominoDeposition.Cell.RootTail
public import TetrominoDeposition.Cell.RootMultiplier

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Chord

theorem scaleRatios : ScaleRatios := by
  intro P hP v hv he a w _ hw B S W s r hs hr
  have hf := envelope_controlled hP hv he hw hs
  obtain ⟨h₁,h₂⟩ := root_exists hf hr
  refine ⟨?_,h₁,h₂,fun _ hx hx' => root_unique hf hr hx hx',
    scale_width_pos hP hv he hw hs hr,fun _ hk => root_multiplier hf hr hk,
    fun _ hst => envelope_ratios hP hv he hw hs hr hst,fun _ _ hk hq => root_tail hf hr hk hq⟩
  intro x k hx hk
  exact ⟨hf.lower _ hx,hf.mono _ _ hx (le_mul_of_one_le_left hx.le hk),hf.growth _ _ hx hk⟩

end TetrominoDeposition.Cell
