/-
Le Chen. Concatenation and the lower speed estimate on the integer line. Book, Chapter 4.
-/module

public import TetrominoDeposition.Cell.ChernoffSlope

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → ℝ} {m : ℕ} {F : Ω → Gains m} {a θ : ℝ}

def samples (F : Ω → Gains m) (i : Fin m) (ω : Ω) := F ω i

lemma sample_law (hz : AEMeasurable Z P) (h : HasLaw F (draws m (P.map Z)) P)
    (i : Fin m) : IdentDistrib (samples F i) Z P P := by
  have : IsProbabilityMeasure (P.map Z) := (Measure.isProbabilityMeasure_map_iff hz).mpr
    inferInstance
  have mi : Measurable (Function.eval i : Gains m → ℝ) := measurable_pi_apply i
  have mf := h.aemeasurable
  refine ⟨mi.comp_aemeasurable mf,hz,?_⟩
  change P.map (Function.eval i ∘ F) = _
  rw [← AEMeasurable.map_map_of_aemeasurable mi.aemeasurable mf,h.map_eq,draws,
    Measure.pi_map_eval]
  simp

lemma sample_indep (hz : AEMeasurable Z P) (h : HasLaw F (draws m (P.map Z)) P) :
    iIndepFun (samples F) P := by
  have m (i : Fin m) := (sample_law hz h i).aemeasurable_fst
  rw [iIndepFun_iff_map_fun_eq_pi_map m]
  simp_rw [fun i => (sample_law hz h i).map_eq]
  exact h.map_eq

lemma sample_mgf (hz : AEMeasurable Z P) (h : HasLaw F (draws m (P.map Z)) P) (θ : ℝ) :
    mgf (∑ i, samples F i) P θ = mgf Z P θ ^ m := by
  rw [(sample_indep hz h).mgf_sum₀ (fun i => (sample_law hz h i).aemeasurable_fst)]
  simp_rw [fun i => mgf_congr_of_identDistrib _ _ (sample_law hz h i) θ]
  simp

end TetrominoDeposition.Cell
