/-
Le Chen. The single cell on the line, score and height, reflection, and tilt. Book, Chapters 1
and 4.
-/
module

public import TetrominoDeposition.Cell.SingleTrial

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {side : EndFixed} {u v : ℝ} {z : ℤ} {t : Time}

lemma left_trial_move {n : Counts} {b : Bits} (hn : good n) (hc : n (-1) t = 1)
    (hb : b (-1,0) = true) : 0 ≤ passage n (marks b) 0 t 0 (-1) := by
  have hp : 0 < n (-1) t := hc ▸ by decide
  have hle := arrival_horizon n (-1) t 0
  have hf := (fires_iff_index hn.1 (marks b) hle (cell true)).mpr
    ⟨0,hp,rfl,congrArg cell hb⟩
  have hh : offers (cell true) ((-1)-(-1)) (0-(-1)) := by unfold offers; decide
  exact passage_join_nonneg hn bot_le hle (offer_route hn hf hh) (passage_stay hn hle)

lemma trial_gain (h : MarkedClocks α P N B) (t : Time) (u : ℝ) :
    Real.exp (-(t:ℝ)) * (t:ℝ) * (α:ℝ) * u ≤
      ∫ ω, scoreFromZero N (marks ∘ B) .input u 0 t ω ∂P := by
  obtain ⟨hm,he⟩ := left_trial_mass h t
  have hi : Integrable ((leftTrial N B t).indicator fun _ => u) P :=
    (integrable_const u).indicator hm
  rw [← he,← smul_eq_mul,← setIntegral_const,← integral_indicator hm]
  refine integral_mono_ae hi (fromZero_int (cell_inputs h) _ _ _ _) ?_
  filter_upwards [search_event (P:=P) (N:=N) h.1] with ω hw
  by_cases hx : ω ∈ leftTrial N B t
  · rw [indicator_of_mem hx]
    have hg := (connect_leg (left_trial_move hw.1 hx.1 hx.2) u).to_input
      (v:=initialWindow t) hw.1 hw.2
    simpa [scoreFromZero,scores] using hg
  · rw [indicator_of_notMem hx]
    exact lineScore_nonneg hw.1 hw.2

end TetrominoDeposition.Cell
