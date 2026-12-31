/-
Le Chen. Probability bounds after fixing the future clocks. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapFiber
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
  {μ : Measure S} {ν : Measure T} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {E : Set T} {F : Set (S × T)} {c δ : ℝ}

lemma fiber_right (hc : 0 ≤ c) (he : NullMeasurableSet E ν)
    (h : ∀ᵐ y ∂ν, y ∈ E → c ≤ μ.real {x | (x,y) ∈ F}) :
    c*ν.real E ≤ (μ.prod ν).real F := by
  let U := toMeasurable (μ.prod ν) F
  have hm : NullMeasurableSet U (μ.prod ν) := (measurableSet_toMeasurable _ _).nullMeasurableSet
  have hs : F ⊆ U := subset_toMeasurable _ _
  have hU : (ν.prod μ).real (Prod.swap ⁻¹' U) = (μ.prod ν).real F := by
    unfold Measure.real
    rw [Measure.measurePreserving_swap.measure_preimage hm]
    exact congrArg ENNReal.toReal (measure_toMeasurable _)
  refine le_trans ?_ hU.le
  refine fiber_lower hc he ?_
  filter_upwards [h] with y hy he'
  exact (hy he').trans (measureReal_mono fun _ hx => hs hx)

lemma fiber_upper (hc : c ≤ 1) (hc' : 0 ≤ c) (he : ν.real Eᶜ ≤ δ)
    (hf : NullMeasurableSet F (μ.prod ν))
    (h : ∀ᵐ y ∂ν, y ∈ E → μ.real {x | (x,y) ∈ F} ≤ c) :
    (μ.prod ν).real F ≤ δ+c := by
  let U := toMeasurable ν Eᶜ
  have hm : MeasurableSet U := measurableSet_toMeasurable _ _
  have hu : ν.real U ≤ δ := by
    simpa only [U,Measure.real,measure_toMeasurable] using he
  have hp : (1-c)*ν.real Uᶜ ≤ (μ.prod ν).real Fᶜ := by
    refine fiber_right (sub_nonneg.mpr hc) hm.compl.nullMeasurableSet ?_
    filter_upwards [h] with y hy hy'
    have he' : y ∈ E := not_not.mp fun hn => hy' (subset_toMeasurable _ _ hn)
    have h₁ := hy he'
    let R := {x | (x,y) ∈ F}
    have h₂ : μ.real univ ≤ μ.real (R ∪ Rᶜ) := by rw [union_compl_self]
    rw [probReal_univ] at h₂
    change 1-c ≤ μ.real Rᶜ
    exact sub_le_iff_le_add'.mpr ((h₂.trans (measureReal_union_le _ _)).trans
      (add_le_add h₁ le_rfl))
  rw [probReal_compl_eq_one_sub₀ hf,probReal_compl_eq_one_sub hm] at hp
  linarith only [hu,hp,mul_nonneg hc' (measureReal_nonneg (μ:=ν) (s:=U))]

end Diagram

end TetrominoDeposition.Ages
