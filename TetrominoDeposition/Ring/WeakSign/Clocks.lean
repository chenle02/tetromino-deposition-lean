/-
Le Chen. The means on the site-local lift in physical time. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.WeakSign.Letters
public import TetrominoDeposition.Ring.SpeedClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.WeakSign

open Graphical Lift

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {B : Ω → Cell.Bits} {L : ℕ} [NeZero L]

/-- The flat column at the origin read with a mark row at each site. -/
def column (L : ℕ) [NeZero L] (N : Ω → Counts) (B : Ω → Cell.Bits) (t : Time) (ω : Ω) : ℝ :=
  height (letter L (N ω) (B ω)) (total (sites L (N ω)) t) 0

lemma statistics (h : MarkedClocks α P N B) (hL : 3 ≤ L) (t : Time) :
    Statistics P (fun ω => height (letter L (N ω) (B ω)) (total (sites L (N ω)) t)) := by
  obtain ⟨hz,hi⟩ := letter_law (M := L) h
  have mk := (colourRanks_law L h).1
  exact statistics_height (wordDynamics hL) (cell_admissible hL α) hz
    (T := fun ω => total (sites L (N ω)) t) mk.eval
    (hi.comp (measurable_pi_apply t) measurable_id)
    (poisson_memLp mk.eval (total_law L h.1 t))

lemma column_integrable (h : MarkedClocks α P N B) (hL : 3 ≤ L) (t : Time) :
    Integrable (column L N B t) P :=
  ((statistics h hL t).2.2.1 0).integrable one_le_two

lemma column_limit (h : MarkedClocks α P N B) (hL : 3 ≤ L) :
    Tendsto (fun t : Time => (∫ ω, column L N B t ω ∂P) / (t : ℝ)) atTop
      (𝓝 ((L : ℝ) * launchSpeed L (Cell.cellLaw α))) := by
  obtain ⟨hz,hi⟩ := letter_law (M := L) h
  have he := (clock_limit (cell_admissible hL α) hz h.1 hi (statistics h hL)).2.2 0
  simpa only [column,integral_div] using mean_of_l1 he.1 he.2

end TetrominoDeposition.Ring.WeakSign
