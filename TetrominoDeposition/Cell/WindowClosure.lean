/-
Le Chen. Connecting the origin to a short interval of columns on the line. Book, Chapters 1
and 4.
-/
module

public import TetrominoDeposition.Cell.LongLimit
public import TetrominoDeposition.Cell.ConnectionBound

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

theorem speedWindow.{u} : SpeedWindow.{u} := by
  intro μ _ hμ Ω _ P _ N B h
  have hc := connection_bound h hμ
  refine ⟨hc,?_⟩
  obtain ⟨d,hd,he⟩ := hc
  intro side u ε hε
  let v := lineSpeed P N B side u
  have hv : 0 ≤ v := zero_le_one.trans (speed_bounds h side u).1
  obtain ⟨β,δ,hβ,hδ,h₁,h₂,h₃⟩ := choose_width (v:=v) hd hε u
  refine ⟨δ,hδ,h₁,?_⟩
  have lim := (long_limit h side u hβ).add (connection_error_limit h₂)
  rw [zero_add] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
     (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with T hT
  exact (window_union h side hv hβ hδ h₃ hT).trans
    (add_le_add_right (failed_bound hd he hδ β side T) _)
end TetrominoDeposition.Cell
