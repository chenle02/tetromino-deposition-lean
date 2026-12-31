/-
Le Chen. Finite-time bias for one cell on the line. Book, Chapters 4 and 14.
-/
module

public import TetrominoDeposition.Cell.RandomBox

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval} {M : Ω → Marks}
  {u U θ D : ℝ} {z : ℤ} {s t : Time}

def secondScore (N : Ω → Counts) (M : Ω → Marks) (u : ℝ) (z : ℤ) (t : Time) (ω : Ω) :=
  lineScore (N ω) (M ω) z (moveWindow t (initialWindow t)) .output u

def cellMean (P : Measure Ω) (N : Ω → Counts) (M : Ω → Marks) (u : ℝ) (z : ℤ) (t : Time) :=
  ∫ ω, scoreFromZero N M .output u z t ω ∂P

def joinedGain (N : Ω → Counts) (M : Ω → Marks) (u : ℝ) (z : ℤ) (t : Time) (ω : Ω) :=
  scoreFromZero N M .output u z (t+t) ω - secondScore N M u z t ω

lemma secondScore_law (h : MarkedClocks α P N B) (u : ℝ) (z : ℤ) (t : Time) :
    IdentDistrib (secondScore N (marks ∘ B) u z t)
      (scoreFromZero N (marks ∘ B) .output u z t) P P :=
  (field_split (cell_inputs h) t).2.comp (observe_meas .output u t z).fst

lemma gain_mean (h : MarkedClocks α P N B) (u : ℝ) (z : ℤ) (t : Time) :
    let M := marks ∘ B
    let m := cellMean P N M u z
    Integrable (joinedGain N M u z t) P ∧
      (∫ ω, joinedGain N M u z t ω ∂P) = m (t+t) - m t := by
  have hi := fromZero_int (cell_inputs h) .output u z
  have hh := secondScore_law h u z t
  have hg := hh.integrable_iff.mpr (hi t)
  refine ⟨(hi (t+t)).sub hg,?_⟩
  unfold joinedGain
  rw [integral_sub (hi _) hg,hh.integral_eq]
  rfl

end TetrominoDeposition.Cell
