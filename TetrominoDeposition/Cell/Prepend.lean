/-
Le Chen. Concatenation and the lower speed estimate on the integer line. Book, Chapter 4.
-/module

public import TetrominoDeposition.Cell.BlockTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

abbrev Gains (m : ℕ) := Fin m → ℝ
def prepend (m : ℕ) (p : ℝ × Gains m) : Gains (m+1) := Fin.cons p.1 p.2

lemma prepend_meas (m : ℕ) : Measurable (prepend m) := by
  apply Measurable.of_eval
  intro i
  cases i using Fin.cases with
  | zero => simpa only [prepend,Fin.cons_zero] using
      (measurable_fst : Measurable (Prod.fst : ℝ × Gains m → ℝ))
  | succ i => simp only [prepend,Fin.cons_succ]; exact measurable_snd.eval

def draws (m : ℕ) (ν : Measure ℝ) : Measure (Gains m) := Measure.pi fun _ => ν

lemma prepend_law (m : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    (ν.prod (draws m ν)).map (prepend m) = draws (m+1) ν := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ) 0
  have g := MeasurePreserving.symm e (measurePreserving_piFinSuccAbove
    (fun _ : Fin (m+1) => ν) 0)
  have h : ⇑e.symm = prepend m := by
    funext z
    simp only [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv_apply,
      Fin.insertNth_zero',prepend]
  rw [← h]
  exact g.map_eq

lemma draws_prob (m : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (draws m ν) := by unfold draws; infer_instance

end TetrominoDeposition.Cell
