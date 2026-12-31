/-
Le Chen. Connecting the origin to a short interval of columns on the line. Book, Chapters 1
and 4.
-/
module

public import TetrominoDeposition.Cell.MovingMark
public import TetrominoDeposition.Cell.ClockMean

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]

variable {u : ℝ} {side : EndFixed} {z : ℤ} {t T a : Time} {m : ℕ} {x y : ℤ} {g : Mark}

lemma independent_test {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {P : Measure Ω} {X : Ω → E} {Y : Ω → F} {A : Set E} {D : Set F}
    (hi : IndepFun X Y P) (ha : MeasurableSet A) (hd : MeasurableSet D) :
    P.real (X ⁻¹' A ∩ Y ⁻¹' D) = P.real (X ⁻¹' A) * P.real (Y ⁻¹' D) := by
  simp only [measureReal_def,hi.measure_inter_preimage_eq_mul A D ha hd,ENNReal.toReal_mul]

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
lemma trial_mass (h : Inputs μ P N B) (i : ℤ) (g : Mark) :
    P.real ((atCut 1 ∘ recordOf N B) ⁻¹' trial i g) = trialProb μ g := by
  let X := fun ω => N ω i 1
  let Y := fun ω => B ω (i,0)
  have e : (atCut 1 ∘ recordOf N B) ⁻¹' trial i g = X ⁻¹' {1} ∩ Y ⁻¹' {g} := by
    ext ω
    exact trial_stop (recordOf N B ω) i g
  have hi : IndepFun X Y P := h.2.2.1.comp
    (show Measurable (fun n : Counts => n i 1) by fun_prop) (measurable_pi_apply (i,0))
  have mx : Measurable X := h.1.1.eval.eval
  have my : Measurable Y := h.2.1.eval
  have hx : P.map X = poissonMeasure 1 := total_law h.1 _ _
  have hy : P.map Y = μ := (h.2.2.2.2 _).map_eq
  rw [e,independent_test hi (measurableSet_singleton _) (measurableSet_singleton _),
    measureReal_def,measureReal_def P,← Measure.map_apply mx (measurableSet_singleton _),
    ← Measure.map_apply my (measurableSet_singleton _),hx,hy,← measureReal_def,
    poissonMeasure_real_singleton]
  simp [trialProb,measureReal_def]

omit [IsProbabilityMeasure μ] in
lemma trial_bounds (h : Inputs μ P N B) (hg : 0 < μ.real {g}) :
    0 < trialProb μ g ∧ trialProb μ g ≤ 1 := by
  refine ⟨mul_pos (Real.exp_pos _) hg,?_⟩
  rw [← trial_mass h 0]
  exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ

end TetrominoDeposition.Cell
