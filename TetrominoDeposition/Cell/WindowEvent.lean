/-
Le Chen. Connecting the origin to a short interval of columns on the line. Book, Chapters 1
and 4.
-/
module

public import TetrominoDeposition.Cell.ConnectionCost
public import TetrominoDeposition.Cell.BlockFields

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]

variable {u : ℝ} {side : EndFixed} {z : ℤ} {t T a : Time} {m : ℕ} {x y : ℤ} {g : Mark}

def highSet (side : EndFixed) (u v δ : ℝ) (T : ℕ) : Set ScoreField :=
  {X | ∃ j : ℕ, j < ⌊δ*T⌋₊ ∧ v*T < (observe side u T j X).1}

lemma high_meas (side : EndFixed) (u v δ : ℝ) (T : ℕ) :
    MeasurableSet (highSet side u v δ T) :=
  test_exists fun j => (test_const (j < ⌊δ*T⌋₊)).inter
    (measurableSet_lt measurable_const (observe_meas side u T j).fst)

def shiftedHigh (N : Ω → Counts) (B : Ω → Marks)
    (side : EndFixed) (u v δ : ℝ) (T m : ℕ) : Set Ω :=
  (laterScores (scoringStart side m) ∘ sampleScores N B) ⁻¹' highSet side u v δ T

lemma shifted_mass (h : Inputs μ P N B) (side : EndFixed) (u v δ : ℝ) (T m : ℕ) :
    P.real (highWindow N B side u v δ T) = P.real (shiftedHigh N B side u v δ T m) := by
  have hd := (field_split h (scoringStart side m)).2
  have hm := high_meas side u v δ T
  change P.real (sampleScores N B ⁻¹' highSet side u v δ T) = _
  rw [shiftedHigh,measureReal_def,measureReal_def,
    ← Measure.map_apply_of_aemeasurable hd.aemeasurable_fst hm,
    ← Measure.map_apply_of_aemeasurable hd.aemeasurable_snd hm,hd.map_eq]

end TetrominoDeposition.Cell
