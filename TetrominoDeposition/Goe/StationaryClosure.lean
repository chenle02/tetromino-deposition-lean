/-
Le Chen. **L:goe-stationary, E:goe-stationary-1**: the statement `ProfileScaling` of
`Goe.StationaryTarget`. Book, Chapter 18.
-/
module

public import TetrominoDeposition.Goe.StationaryValues
import TetrominoDeposition.Goe.StationarySquares
import TetrominoDeposition.Gaussian.ReplacementClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology ENNReal

namespace TetrominoDeposition.Goe

open Graphical Gaussian

namespace Scaling

/-- The limit in law, from the comparison with the walk. -/
theorem path_limit {σ : Law} [IsProbabilityMeasure σ] {D : ℝ≥0} {β : Measure C(ℝ, ℝ)}
    [IsProbabilityMeasure β] (hp : ProfileInput σ) (hβ : BrownianLaw D β) {a C : ℝ} {n₀ : ℕ}
    (ha : 0 < a) (hC : 0 < C) (hR : ReplacesWalk σ D a C n₀) : ScaledLimit σ β := by
  refine ⟨scaledCurve, fun _ _ _ => rfl, tendsto_paths scaledCurve_measurable (fun J U hU => ?_)
    fun k e he η hη => path_steady hp k e he η hη⟩
  have mv := (values_continuous J).measurable
  have pv : IsProbabilityMeasure (β.map (curveValues J)) :=
    (Measure.isProbabilityMeasure_map_iff mv.aemeasurable).2 inferInstance
  have t := ProbabilityMeasure.le_liminf_measure_open_of_tendsto
    (path_values hp hβ ha hC hR J).tendsto hU
  have e1 : ((β.map (curveValues J)).map id) U = β (curveValues J ⁻¹' U) := by
    rw [Measure.map_id, Measure.map_apply mv hU.measurableSet]
  have e2 (n : ℝ) : (σ.map fun Y => curveValues J (scaledCurve n Y)) U =
      σ {Y | curveValues J (scaledCurve n Y) ∈ U} :=
    Measure.map_apply (mv.comp (scaledCurve_measurable n)) hU.measurableSet
  calc β (curveValues J ⁻¹' U) = ((β.map (curveValues J)).map id) U := e1.symm
    _ ≤ atTop.liminf fun n => (σ.map fun Y => curveValues J (scaledCurve n Y)) U := t
    _ = _ := by simp only [e2]

end Scaling

/-- **L:goe-stationary, E:goe-stationary-1.** -/
theorem profileScaling : ProfileScaling := by
  intro α hα σ _ D hf hD
  obtain ⟨δ, h0, h1, hp, hm, hv, hs⟩ := squaresExport α hα σ D hf hD
  obtain ⟨a, C, n₀, ha, hC, _, hR⟩ := conditionalReplacement σ δ D h0 h1 hp hm hv hs
  obtain ⟨β, pβ, hβ⟩ := Scaling.brownianLaw_exists D
  refine ⟨⟨β, pβ, hβ, Scaling.path_limit hp hβ ha hC hR⟩, hD.2.congr fun j => ?_⟩
  rw [variance_of_integral_eq_zero (hp.2.1 j).1.aemeasurable (hp.2.1 j).2]

end TetrominoDeposition.Goe
