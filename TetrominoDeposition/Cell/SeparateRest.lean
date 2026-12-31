/-
Le Chen. The deterministic cut in the line model. Book, Chapters 2 and 4.
-/
module

public import TetrominoDeposition.Cell.RestartTarget
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω E A : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace A]
  {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → E} {f : E → A} {g : E → E}

/-- Test a prefix and the independent remainder on two independent copies. -/
lemma separate_rest (m : Measurable X) (mf : Measurable f) (mg : Measurable g)
    (hi : IndepFun (f ∘ X) (g ∘ X) P) (he : IdentDistrib (g ∘ X) X P P) :
    let Q := P.map X
    Q.map (fun x => (f x,g x)) = (Q.prod Q).map (Prod.map f id) := by
  have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff m.aemeasurable).mpr inferInstance
  dsimp only
  rw [Measure.map_map (mf.prodMk mg) m, ← Measure.map_prod_map _ _ mf measurable_id,
    Measure.map_id,Measure.map_map mf m]
  exact (hi.map_prod_eq_prod_map_map (mf.comp m).aemeasurable
    (mg.comp m).aemeasurable).trans (congrArg (Measure.prod _) he.map_eq)

variable {F G : Type*} [MeasurableSpace F] [MeasurableSpace G]
  {Q : Measure E} {R : Measure F} [SFinite Q] [SFinite R]

omit [IsProbabilityMeasure P] in
/-- A change of law on the second coordinate may depend on the first.
The original measure is a product. -/
lemma map_by_sections {k : Ω × E → G} {l : Ω × F → G}
    (mk : Measurable k) (ml : Measurable l)
    (h : ∀ x, Q.map (fun y => k (x,y)) = R.map (fun y => l (x,y))) :
    (P.prod Q).map k = (P.prod R).map l := by
  ext s hs
  rw [Measure.map_apply mk hs,Measure.map_apply ml hs,Measure.prod_apply (mk hs),
    Measure.prod_apply (ml hs)]
  refine lintegral_congr fun x => ?_
  have hx := congrArg (fun ν : Measure G => ν s) (h x)
  have mk' : Measurable (fun y => k (x,y)) := mk.comp (measurable_const.prodMk measurable_id)
  have ml' : Measurable (fun y => l (x,y)) := ml.comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply mk' hs,Measure.map_apply ml' hs] at hx
  exact hx

end TetrominoDeposition.Cell
