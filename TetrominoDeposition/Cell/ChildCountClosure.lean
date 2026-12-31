/-
Le Chen. Variance contributions under subdivision of a time interval. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.CountCost

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Chord

theorem childCount : ChildCount.{v} := by
  intro α Ω _ P _ N M hc T hT w Φ hΦ D G hg s j _hj ht R
  obtain ⟨ρ,hρ,hr,J,hj,hd⟩ := build_model hc
  have he := (equal_projection hr hj hd T w).comp hΦ
  have h := he.memLp_snd hg
  let X := h.toLp _
  have hp : RecordModel P ρ J D G X := ⟨hj,hd,h.coeFn_toLp⟩
  refine ⟨hp.initial hr ht,hp.fresh_sum hr s j,?_,?_⟩
  · intro l n _hn hl
    exact ⟨hp.count hr hl j,fun i _ k hk => hp.identity hr ((i:Time)*s) hl hk⟩
  intro C π A Y S hC hπ hY hY' hu
  exact ⟨hp.upper hr hC hπ hu,calibrated_price hT ht hC hπ hY hY' A⟩

end TetrominoDeposition.Cell
