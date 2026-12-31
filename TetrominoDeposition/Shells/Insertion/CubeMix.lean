/-
Le Chen. S6 insertion. Marginals of a finite mixture of ordered atoms. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Insertion.CubeHull
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Shells.Insertion

variable {ι Z : Type} [MeasurableSpace Z]

def cubeMix (w : ι → ℝ) (p : ι → Z) : Measure Z :=
  Measure.sum fun i => ENNReal.ofReal (w i) • Measure.dirac (p i)

variable [Fintype ι] {w : ι → ℝ}

lemma cube_mix_prob (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (p : ι → Z) :
    IsProbabilityMeasure (cubeMix w p) := by
  constructor
  rw [cubeMix, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i), hs, ENNReal.ofReal_one]

lemma cube_marginal [MeasurableSingletonClass Z] {X : Type} [DecidableEq X]
    [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X]
    {μ : Measure X} [IsProbabilityMeasure μ] (hw : ∀ i, 0 ≤ w i)
    (p : ι → Z) (q : Z → X) (mq : Measurable q)
    (hm : (∑ i, w i • (Pi.single (q (p i)) 1 : X → ℝ)) = cubeMass μ) :
    (cubeMix w p).map q = μ := by
  apply Measure.ext_of_singleton
  intro x
  have e : (∑ i, if q (p i) = x then w i else 0) = μ.real {x} := by
    refine Eq.trans ?_ (congrFun hm x)
    rw [Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : q (p i) = x
    · simp [h]
    · simp [h, Ne.symm h]
  rw [Measure.map_apply mq (measurableSet_singleton x), cubeMix,
    Measure.sum_apply _ (mq (measurableSet_singleton x)), tsum_fintype]
  refine Eq.trans ?_ (ofReal_measureReal (measure_ne_top μ {x}))
  rw [← e, ENNReal.ofReal_sum_of_nonneg (fun i _ => by split <;> [exact hw i; exact le_rfl])]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : q (p i) = x <;> simp [Set.indicator, h]

end TetrominoDeposition.Shells.Insertion
