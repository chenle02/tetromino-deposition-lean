/-
Le Chen. Spatial invariance of the clock and bond record. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleSeparatedTranslate

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace TetrominoDeposition.Endgame.Triple.Separation

open Graphical

variable {Ω : Type*}

def rebase (data : LocalData Ω) (d : ℤ) : Ω × Profile ℝ → WindowRecord :=
  Prod.map (fun ω => (shift d (data.N ω), data.A ω ∘ Cell.bitShift d))
    (fun X => shift d (bonds X))

variable [MeasurableSpace Ω] {P : Measure Ω} {data : LocalData Ω} {α : unitInterval}
  {ν : Gaussian.Law} {D : ℝ≥0}

lemma rebase_meas (hc : MarkedClocks α P data.N data.A) (d : ℤ) :
    Measurable (rebase data d) := by
  have h := Cell.shifted_inputs hc d
  exact (h.1.1.prodMk h.2.1).prodMap (Measurable.of_eval fun i =>
    (measurable_pi_apply (i+d)).comp bonds_meas)

lemma bonds_law [IsProbabilityMeasure ν] (hw : Gaussian.Walk ν D) (d e : ℤ) :
    IdentDistrib (fun X => shift d (bonds X)) (fun X => shift e (bonds X)) ν ν := by
  have h (a : ℤ) : iIndepFun (fun i X => bonds X (i+a)) ν :=
    hw.2.1.precomp (g := fun i => i+a) (fun _ _ => add_right_cancel)
  exact Cell.independent_family (h d) (h e) (fun _ => bonds_meas.eval)
    (fun _ => bonds_meas.eval) (fun i =>
      (hw.2.2 (i+d)).map_eq.trans (hw.2.2 (i+e)).map_eq.symm)

/-- Shifts of the increments have the same law. The value of the
profile at the output is removed separately by the path reader. -/
lemma rebase_law [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    (hc : MarkedClocks α P data.N data.A) (hw : Gaussian.Walk ν D) (d e : ℤ) :
    IdentDistrib (rebase data d) (rebase data e) (P.prod ν) (P.prod ν) := by
  have h := Cell.input_law (Cell.shifted_inputs hc d) (Cell.shifted_inputs hc e)
  have u := bonds_law hw d e
  refine ⟨(rebase_meas hc d).aemeasurable, (rebase_meas hc e).aemeasurable, ?_⟩
  unfold rebase
  rw [← Measure.map_prod_map_of_aemeasurable P ν h.aemeasurable_fst u.aemeasurable_fst,
    ← Measure.map_prod_map_of_aemeasurable P ν h.aemeasurable_snd u.aemeasurable_snd,
    h.map_eq, u.map_eq]

end TetrominoDeposition.Endgame.Triple.Separation
