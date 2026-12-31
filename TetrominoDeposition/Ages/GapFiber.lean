/-
Le Chen. Testing a selected site against the fresh variable first. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapRow
import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

lemma fiber_lower {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    {μ : Measure S} {ν : Measure T} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {E : Set S} {F : Set (S × T)} {c : ℝ} (hc : 0 ≤ c) (he : NullMeasurableSet E μ)
    (h : ∀ᵐ x ∂μ, x ∈ E → c ≤ ν.real {y | (x,y) ∈ F}) :
    c*μ.real E ≤ (μ.prod ν).real F := by
  let U := toMeasurable (μ.prod ν) F
  have hm : MeasurableSet U := measurableSet_toMeasurable _ _
  have hs : F ⊆ U := subset_toMeasurable _ _
  have hg : ENNReal.ofReal c*μ E ≤ μ.prod ν F := by
    rw [← measure_toMeasurable F,Measure.prod_apply hm,
      ← setLIntegral_const,← lintegral_indicator₀ he]
    refine lintegral_mono_ae ?_
    filter_upwards [h] with x hx
    by_cases hh : x ∈ E
    · rw [Set.indicator_of_mem hh]
      exact (ENNReal.ofReal_le_of_le_toReal (hx hh)).trans
        (measure_mono fun y hy => hs hy)
    rw [Set.indicator_of_notMem hh]
    exact bot_le
  have ht := ENNReal.toReal_mono (measure_ne_top _ _) hg
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc] at ht

end Diagram

end TetrominoDeposition.Ages
