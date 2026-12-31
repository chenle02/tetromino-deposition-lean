module

public import TetrominoDeposition.Cell.PoissonPair
public import TetrominoDeposition.Cell.HitBlocks
public import TetrominoDeposition.Cell.SplitEvent

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

/-- The product binomial calculation takes place at each atom of the
output law. It does not condition on an event of possibly zero mass. -/
theorem blockSplit : BlockSplit := by
  intro ι _ α r base disjoint Ω _ P _ Z B mz iz lz mb ib lb hi
  have hz : P.map Z = Measure.pi (fun i => poissonMeasure (r i)) := by
    refine (iz.map_fun_eq_pi_map (fun i => (lz i).aemeasurable)).trans ?_
    exact congrArg Measure.pi (funext fun i => (lz i).map_eq)
  have hm := random_blocks_measurable mz mb base
  refine ⟨hm.aemeasurable, Measure.ext_of_singleton fun q => ?_⟩
  let n := totals q
  let k := fun i => (q i).1
  let f := fun b i => hits b (base n i) (n i)
  have mf : Measurable f := Measurable.of_eval fun i => hits_measurable (base n i) (n i)
  have hb : P.map (f ∘ B) = Measure.pi (fun i => binomial (n i) α) :=
    hits_joint mb ib lb (base n) n (disjoint n)
  rw [Measure.map_apply hm (measurableSet_singleton q), split_event,
    hi.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton n)
      (mf (measurableSet_singleton k))]
  change P (Z ⁻¹' {n}) * P ((f ∘ B) ⁻¹' {k}) = _
  rw [← Measure.map_apply mz (measurableSet_singleton n),
    ← Measure.map_apply (mf.comp mb) (measurableSet_singleton k), hz, hb,
    Measure.pi_singleton, Measure.pi_singleton, Measure.pi_singleton, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => split_mass α (r i) (q i).1 (q i).2

end TetrominoDeposition.Cell
