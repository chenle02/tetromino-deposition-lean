/-
Le Chen. S6 insertion. Product law on the residual axis and the selected codes. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Insertion.SplitFactor

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ Tag RecordZ)
open Graphical (Time)

namespace Split

variable {K : Type} [Fintype K] {R : AxisZ → AxisZ} {C : K → AxisZ → Code}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure AxisZ} [IsProbabilityMeasure μ] {f : Ω → AxisZ}

lemma joint (hf : MeasurePreserving f P μ) (hr : Measurable R)
    (hc : ∀ i, Measurable (C i)) (hh : Resample P μ f R C) :
    MeasurePreserving (fun X => (R X,fun i => C i X)) μ
      ((μ.map R).prod (Measure.pi fun i => μ.map (C i))) := by
  let g := fun X => (R X,fun i => C i X)
  have hg : Measurable g := hr.prodMk (Measurable.of_eval hc)
  refine ⟨hg,?_⟩
  refine (Measure.prod_eq_generateFrom MeasurableSpace.generateFrom_measurableSet
    generateFrom_pi MeasurableSpace.isPiSystem_measurableSet isPiSystem_pi
    (μ.map R).toFiniteSpanningSetsIn
    (Measure.FiniteSpanningSetsIn.pi fun i => (μ.map (C i)).toFiniteSpanningSetsIn) ?_).symm
  rintro A hA _ ⟨S,hS,rfl⟩
  have ha : MeasurableSet A := hA
  have hs : ∀ i, MeasurableSet (S i) := fun i => hS i (mem_univ i)
  have he : g ⁻¹' (A ×ˢ univ.pi S) = rect R C A S Finset.univ := by
    ext X
    simp [g,Set.mem_pi,rect]
  rw [Measure.map_apply hg (ha.prod (MeasurableSet.univ_pi hs)),he,
    rect_mass hf hr hc hh ha hs,Measure.map_apply hr ha,Measure.pi_pi]
  refine congrArg (fun v => μ (R ⁻¹' A) * v) (Finset.prod_congr rfl ?_)
  exact fun i _ => (Measure.map_apply (hc i) (hs i)).symm

end Split

end TetrominoDeposition.Shells.Insertion
