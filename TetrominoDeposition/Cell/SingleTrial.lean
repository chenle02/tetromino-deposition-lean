/-
Le Chen. The single cell on the line, score and height, reflection, and tilt. Book, Chapters 1
and 4.
-/
module

public import TetrominoDeposition.Cell.EvenVelocity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {side : EndFixed} {u v : ℝ} {z : ℤ} {t : Time}

def leftTrial (N : Ω → Counts) (B : Ω → Bits) (t : Time) : Set Ω :=
  {ω | N ω (-1) t = 1 ∧ B ω (-1,0) = true}

omit [IsProbabilityMeasure P] in
lemma left_trial_mass (h : MarkedClocks α P N B) (t : Time) :
    MeasurableSet (leftTrial N B t) ∧
      P.real (leftTrial N B t) = Real.exp (-(t:ℝ)) * (t:ℝ) * (α:ℝ) := by
  let X := fun ω => N ω (-1) t
  let Y := fun ω => B ω (-1,0)
  have mx : Measurable X := h.1.1.eval.eval
  have my : Measurable Y := h.2.1.eval
  have hi : IndepFun X Y P := h.2.2.1.comp
    (show Measurable (fun n : Counts => n (-1) t) by fun_prop) (measurable_pi_apply (-1,0))
  have hx : P.map X = poissonMeasure t := total_law (N:=N) h.1 _ _
  have hy : P.map Y = bernoulliMeasure true false α := (h.2.2.2.2 _).map_eq
  change MeasurableSet (X ⁻¹' {1} ∩ Y ⁻¹' {true}) ∧ P.real (X ⁻¹' {1} ∩ Y ⁻¹' {true}) = _
  refine ⟨(mx (measurableSet_singleton _)).inter (my (measurableSet_singleton _)),?_⟩
  rw [independent_test hi (measurableSet_singleton _) (measurableSet_singleton _),
    measureReal_def,measureReal_def P,← Measure.map_apply mx (measurableSet_singleton _),
    ← Measure.map_apply my (measurableSet_singleton _),hx,hy,← measureReal_def,
    ← measureReal_def,poissonMeasure_real_singleton,bernoulliMeasure_real_apply_singleton_left _ (by decide)]
  simp

end TetrominoDeposition.Cell
