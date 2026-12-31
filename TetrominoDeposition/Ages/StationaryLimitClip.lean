/-
Le Chen. Removing the two truncations on a product space. Book, Chapter 14.
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace TetrominoDeposition.Ages.Diagram

variable {S Ω : Type*} {F : S × Ω → ℝ} {E : Set Ω}

def stationaryClip (F : S × Ω → ℝ) (E : Set Ω) (n : ℕ) : S × Ω → ℝ :=
  (Prod.snd ⁻¹' E).indicator (fun z => min (F z) (n:ℝ))

lemma stationaryClip_bounds (hn : ∀ z, 0 ≤ F z) (E : Set Ω) (n : ℕ) (z : S × Ω) :
    0 ≤ stationaryClip F E n z ∧ stationaryClip F E n z ≤ F z ∧
    stationaryClip F E n z ≤ (n:ℝ) := by
  by_cases h : z ∈ Prod.snd ⁻¹' E
  · rw [stationaryClip,indicator_of_mem h]
    exact ⟨le_min (hn z) (Nat.cast_nonneg _),min_le_left _ _,min_le_right _ _⟩
  · rw [stationaryClip,indicator_of_notMem h]
    exact ⟨le_rfl,hn z,Nat.cast_nonneg _⟩

variable [MeasurableSpace S] [MeasurableSpace Ω]
  {μ : Measure S} {ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma stationaryClip_integrable (hi : Integrable F (μ.prod ν)) (he : MeasurableSet E) (n : ℕ) :
    Integrable (stationaryClip F E n) (μ.prod ν) :=
  (hi.inf (integrable_const (n:ℝ))).indicator (measurable_snd he)

lemma stationaryClip_tendsto (hi : Integrable F (μ.prod ν)) (hn : ∀ z, 0 ≤ F z)
    {A : ℕ → Set Ω} (he : ∀ n, MeasurableSet (A n))
    (ha : ∀ᵐ ω ∂ν, ∀ᶠ n in atTop, ω ∈ A n) :
    Tendsto (fun n => ∫ z, stationaryClip F (A n) n z ∂μ.prod ν) atTop
      (𝓝 (∫ z, F z ∂μ.prod ν)) := by
  refine tendsto_integral_of_dominated_convergence (F := fun n => stationaryClip F (A n) n) F
    (fun n => (stationaryClip_integrable hi (he n) n).aestronglyMeasurable) hi ?_ ?_
  · intro n
    refine Eventually.of_forall fun z => ?_
    obtain ⟨h₁,h₂,_⟩ := stationaryClip_bounds hn (A n) n z
    rw [Real.norm_eq_abs,abs_of_nonneg h₁]
    exact h₂
  · filter_upwards [Measure.quasiMeasurePreserving_snd.ae ha] with z hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hz,tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (F z))]
      with n h₁ h₂
    rw [stationaryClip,indicator_of_mem (show z ∈ Prod.snd ⁻¹' A n from h₁),min_eq_left h₂]

end TetrominoDeposition.Ages.Diagram
