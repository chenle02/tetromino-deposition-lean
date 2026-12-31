/-
Le Chen. Connecting the origin to a short interval of columns on the line. Book, Chapters 1
and 4.
-/
module

public import TetrominoDeposition.Cell.ConnectionTest
public import TetrominoDeposition.Cell.ScoreMGF

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}

variable {u : ℝ} {side : EndFixed} {z : ℤ} {t T a : Time} {m : ℕ} {x y : ℤ} {g : Mark}

def chance (P : Measure Ω) (N : Ω → Counts) (B : Ω → Marks) (m : ℕ) (x y : ℤ) : ℝ :=
  P.real (recordOf N B ⁻¹' blocked m x y)

lemma fresh_mass (h : Inputs μ P N B) (a : Time) (D : Set Catalogue)
    (hD : MeasurableSet D) :
    P.real ((resumeAt a ∘ recordOf N B) ⁻¹' D) = P.real (recordOf N B ⁻¹' D) := by
  have hd := (cut_inputs h a).2
  rw [measureReal_def,measureReal_def,
    ← Measure.map_apply_of_aemeasurable hd.aemeasurable_fst hD,
    ← Measure.map_apply_of_aemeasurable hd.aemeasurable_snd hD,hd.map_eq]

lemma miss_law (h : Inputs μ P N B) (a : Time) (m : ℕ) (x y : ℤ) :
    P.real {ω | passage (N ω) (B ω) a (a+m) x y < 0} = chance P N B m x y := by
  refine Eq.trans ?_ (fresh_mass h a _ (blocked_meas m x y))
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [search_event h.1] with ω hω
  exact (blocked_shift hω.1 (B ω) a m x y).symm

lemma stay_free (h : Inputs μ P N B) (m : ℕ) (x : ℤ) : chance P N B m x x ≤ 0 := by
  rw [← miss_law h 0]
  refine le_trans (real_event_le (r := ∅) ?_) (le_of_eq measureReal_empty)
  filter_upwards [search_event h.1] with ω hω
  exact fun e => (not_lt_of_ge (passage_stay hω.1 bot_le) e).elim

end TetrominoDeposition.Cell
