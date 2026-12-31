/-
Le Chen. Counts, the complete bit column and the outgoing walk increment. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleSeparatedTarget
public import TetrominoDeposition.Cell.SiteRows
public import TetrominoDeposition.Graphical.Inputs
public import TetrominoDeposition.Endgame.LocalReader

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace TetrominoDeposition.Endgame.Triple.Separation

open Graphical

abbrev Site := ((Time → ℕ) × (ℕ → Bool)) × ℝ

def bonds (X : Profile ℝ) (i : ℤ) : ℝ := X (i+1) - X i

lemma bonds_meas : Measurable bonds :=
  Measurable.of_eval fun i => (measurable_pi_apply (i+1)).sub (measurable_pi_apply i)

variable {Ω : Type*}

def field (data : LocalData Ω) (w : Ω × Profile ℝ) (i : ℤ) : Site :=
  ((data.N w.1 i, Cell.siteBits (data.A w.1) i), bonds w.2 i)

variable [MeasurableSpace Ω] {P : Measure Ω} {data : LocalData Ω} {α : unitInterval}
  {ν : Gaussian.Law} {D : ℝ≥0}

lemma field_meas (hc : MarkedClocks α P data.N data.A) : Measurable (field data) :=
  Measurable.of_eval fun _ =>
    ((hc.1.1.eval.prodMk (Cell.siteBits_meas.comp hc.2.1).eval).comp measurable_fst).prodMk
      (bonds_meas.eval.comp measurable_snd)

/-- The bit column includes all arrivals, even those after the observation. -/
lemma field_indep [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    (hc : MarkedClocks α P data.N data.A) (hw : Gaussian.Walk ν D) :
    iIndepFun (fun i w => field data w i) (P.prod ν) := by
  let f := fun ω i => (data.N ω i, Cell.siteBits (data.A ω) i)
  have mf : Measurable f := Measurable.of_eval fun _ =>
    hc.1.1.eval.prodMk (Cell.siteBits_meas.comp hc.2.1).eval
  have h₁ : MeasurePreserving Prod.fst (P.prod ν) P := measurePreserving_fst
  have h₂ : MeasurePreserving Prod.snd (P.prod ν) ν := measurePreserving_snd
  exact Cell.join_rows (mf.comp measurable_fst) (bonds_meas.comp measurable_snd)
    (pull_indep h₁ (fun _ => mf.eval) (Cell.site_inputs hc))
    (pull_indep h₂ (fun _ => bonds_meas.eval) hw.2.1)
    (indepFun_prod mf bonds_meas)

end TetrominoDeposition.Endgame.Triple.Separation
