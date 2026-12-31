/-
Le Chen. Add an independent input before taking a measurable read. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleMiddleTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Endgame.Triple.AtCut

/-- Independence from the pair consisting of the past and an independent input.
The second output may read both members of this pair together. -/
lemma read_product {Ω U V Z Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace V]
    [MeasurableSpace Z] [MeasurableSpace Y]
    {P : Measure Ω} [IsProbabilityMeasure P] (ν : Measure Z) [IsProbabilityMeasure ν]
    {f : Ω → U} {k : Ω → V} {h : V × Z → Y}
    (hf : Measurable f) (hk : Measurable k) (hi : IndepFun f k P) (hh : Measurable h) :
    (P.prod ν).map (fun w => (f w.1, h (k w.1, w.2))) =
      (P.map f).prod ((P.prod ν).map (fun w => h (k w.1, w.2))) := by
  have joint : MeasurePreserving (fun ω => (f ω, k ω)) P ((P.map f).prod (P.map k)) :=
    ⟨hf.prodMk hk, (indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hk.aemeasurable).mp hi⟩
  have assoc := (measurePreserving_prodAssoc _ _ _).comp (joint.prod (MeasurePreserving.id ν))
  have read : MeasurePreserving h ((P.map k).prod ν) (((P.map k).prod ν).map h) := ⟨hh, rfl⟩
  have pastLaw : MeasurePreserving k P (P.map k) := ⟨hk, rfl⟩
  have marginal : (P.prod ν).map (fun w => h (k w.1, w.2)) = ((P.map k).prod ν).map h :=
    (read.comp (pastLaw.prod (MeasurePreserving.id ν))).map_eq
  rw [marginal]
  exact (((MeasurePreserving.id (P.map f)).prod read).comp assoc).map_eq

end TetrominoDeposition.Endgame.Triple.AtCut
