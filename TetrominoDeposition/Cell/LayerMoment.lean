/-
Le Chen. The score envelope, both scales and truncated moments. Book, Chapter 14. Physical
units at fixed positive α.
-/
module

public import TetrominoDeposition.Cell.LayerCost

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped Topology ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → ℝ} {q π p t k r a b S C x y : ℝ}

lemma layer_moment {μ : Measure Ω} [IsFiniteMeasure μ] {Y : Ω → ℝ}
    (hy : AEMeasurable Y μ) (hn : ∀ ω, 0 ≤ Y ω)
    (hp : μ.real univ ≤ p) (hc : 0 < C)
    (hh : ∀ t : ℝ, C < t → μ.real {ω | t < Y ω} ≤ p*C^2*t^(-2:ℝ)) :
    Integrable Y μ ∧ (∫ ω, Y ω ∂μ) ≤ 2*p*C := by
  have hnn : 0 ≤ᵐ[μ] Y := Eventually.of_forall hn
  have hm : (fun t => μ.real {ω | t < Y ω}) ≤ᵐ[volume.restrict (Ioi 0)] layerCap p C := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
    exact layer_dominate ht ((measureReal_mono (subset_univ _)).trans hp) (hh t)
  obtain ⟨hi,he⟩ := layer_integral hc p
  have hcap : 0 ≤ᵐ[volume] layerCap p C :=
    Eventually.of_forall (layer_nonneg (measureReal_nonneg.trans hp) hc)
  have hf : Integrable Y μ := by
    rw [← lintegral_ofReal_ne_top_iff_integrable hy.aestronglyMeasurable hnn,
      lintegral_eq_lintegral_meas_lt μ hnn hy]
    refine ne_of_lt (lt_of_le_of_lt (lintegral_mono_ae ?_)
      (hi.restrict (s:=Ioi 0)).lintegral_lt_top)
    filter_upwards [hm] with t ht
    simpa only [ofReal_measureReal (measure_ne_top μ _)] using ENNReal.ofReal_le_ofReal ht
  refine ⟨hf,?_⟩
  rw [hf.integral_eq_integral_meas_lt hnn]
  exact (integral_mono_of_nonneg (Eventually.of_forall fun _ => measureReal_nonneg)
    hi.restrict hm).trans ((setIntegral_le_integral hi hcap).trans_eq he)

end Chord

end TetrominoDeposition.Cell
