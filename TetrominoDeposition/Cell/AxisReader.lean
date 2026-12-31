module

public import TetrominoDeposition.Cell.HalfReader

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

def spatial (d : ℤ) (x : ClockField) : ClockField :=
  fun p => x (p.1+d,p.2)

def axisReader (a : ℝ) (d : ℤ) (x : Axis) : Axis :=
  Prod.map (spatial d) (spatial d)
    (if 0 ≤ a then halfReader a.toNNReal x else (halfReader (-a).toNNReal x.swap).swap)

lemma spatial_meas (d : ℤ) : Measurable (spatial d) :=
  Measurable.of_eval fun p => measurable_pi_apply (p.1+d,p.2)

lemma axis_meas : Measurable (fun w : ℝ × ℤ × Axis => axisReader w.1 w.2.1 w.2.2) := by
  have m : Measurable (fun z : ℤ × Axis =>
      Prod.map (spatial z.1) (spatial z.1) z.2) :=
    measurable_from_prod_countable_right fun d =>
      ((spatial_meas d).comp measurable_fst).prodMk ((spatial_meas d).comp measurable_snd)
  let f := fun w : ℝ × ℤ × Axis => if 0 ≤ w.1 then halfReader w.1.toNNReal w.2.2
    else (halfReader (-w.1).toNNReal w.2.2.swap).swap
  have h : Measurable f := by
    have mp : Measurable (fun w : ℝ × ℤ × Axis => (w.1.toNNReal,w.2.2)) :=
      (measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd.snd
    have mn : Measurable (fun w : ℝ × ℤ × Axis => ((-w.1).toNNReal,w.2.2.swap)) :=
      (measurable_real_toNNReal.comp measurable_fst.neg).prodMk
        (measurable_swap.comp measurable_snd.snd)
    have m₁ : Measurable (fun w : ℝ × ℤ × Axis => halfReader w.1.toNNReal w.2.2) :=
      half_meas.comp mp
    have m₂ : Measurable (fun w : ℝ × ℤ × Axis =>
        (halfReader (-w.1).toNNReal w.2.2.swap).swap) := measurable_swap.comp (half_meas.comp mn)
    exact Measurable.ite (measurableSet_le measurable_const measurable_fst) m₁ m₂
  exact m.comp (measurable_snd.fst.prodMk h)

lemma axis_eq (a : ℝ) (d : ℤ) (x : Axis) (hx : ClockPaths x.1) (hy : ClockPaths x.2) :
    axisReader a d x = recenter a d x := by
  unfold axisReader recenter
  rw [half_eq _ hx hy,half_eq _ (z := x.swap) hy hx]
  rfl

end TetrominoDeposition.Cell
