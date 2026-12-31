module

public import TetrominoDeposition.Cell.StreamsTarget
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {I J E F : Type*} [MeasurableSpace E] [MeasurableSpace F]

/-- If two independent arrays each have independent rows, the row
pairs are independent, including for arrays of different types. -/
lemma join_finite [Fintype I] {X : Ω → I → E} {Y : Ω → I → F}
    (mx : Measurable X) (my : Measurable Y)
    (ix : iIndepFun (fun i ω => X ω i) P) (iy : iIndepFun (fun i ω => Y ω i) P)
    (h : IndepFun X Y P) : iIndepFun (fun i ω => (X ω i, Y ω i)) P := by
  let μ (i : I) := P.map (fun ω => X ω i)
  let ν (i : I) := P.map (fun ω => Y ω i)
  let e := MeasurableEquiv.arrowProdEquivProdArrow E F I
  have he : MeasurePreserving e.symm ((Measure.pi μ).prod (Measure.pi ν))
      (Measure.pi (fun i => (μ i).prod (ν i))) :=
    MeasurePreserving.symm e (measurePreserving_arrowProdEquivProdArrow E F I μ ν)
  have hp : MeasurePreserving (fun ω => (X ω,Y ω)) P ((Measure.pi μ).prod (Measure.pi ν)) := by
    refine ⟨mx.prodMk my, ?_⟩
    rw [h.map_prod_eq_prod_map_map mx.aemeasurable my.aemeasurable]
    have ex : P.map X = Measure.pi μ := ix.map_fun_eq_pi_map fun _ => mx.eval.aemeasurable
    have ey : P.map Y = Measure.pi ν := iy.map_fun_eq_pi_map fun _ => my.eval.aemeasurable
    rw [ex, ey]
  refine (iIndepFun_iff_map_fun_eq_pi_map (fun i =>
    (mx.eval.prodMk my.eval).aemeasurable)).2 ((he.comp hp).map_eq.trans ?_)
  exact congrArg Measure.pi (funext fun i =>
    ((h.comp (measurable_pi_apply i) (measurable_pi_apply i)).map_prod_eq_prod_map_map
      mx.eval.aemeasurable my.eval.aemeasurable).symm)

lemma join_rows {X : Ω → I → E} {Y : Ω → I → F}
    (mx : Measurable X) (my : Measurable Y)
    (ix : iIndepFun (fun i ω => X ω i) P) (iy : iIndepFun (fun i ω => Y ω i) P)
    (h : IndepFun X Y P) : iIndepFun (fun i ω => (X ω i, Y ω i)) P := by
  refine iIndepFun_iff_finset.mpr fun s => ?_
  have m : Measurable (fun x : I → E => s.restrict x) :=
    Measurable.of_eval fun i => measurable_pi_apply i.val
  have n : Measurable (fun x : I → F => s.restrict x) :=
    Measurable.of_eval fun i => measurable_pi_apply i.val
  exact join_finite (m.comp mx) (n.comp my)
    (iIndepFun_iff_finset.mp ix s) (iIndepFun_iff_finset.mp iy s) (h.comp m n)

end TetrominoDeposition.Cell
