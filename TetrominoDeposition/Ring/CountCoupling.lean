/-
Le Chen. A common future for two arbitrary initial laws. Book, Chapter 7.
-/
module

public import TetrominoDeposition.Ring.Forget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ] {g : Mark}

instance count_probability (μ : Measure Mark) [IsProbabilityMeasure μ] (n : ℕ)
    (π : Measure (Surface L)) [IsProbabilityMeasure π] :
    IsProbabilityMeasure (countTransition μ n π) :=
  (Measure.isProbabilityMeasure_map_iff (evolve_meas n).aemeasurable).mpr inferInstance

lemma count_coupling (ha : Admissible L μ) (hg : Cell.interacting g)
    (hm : 0 < μ.real {g}) (n : ℕ) (π τ : Measure (Surface L))
    [IsProbabilityMeasure π] [IsProbabilityMeasure τ] {D : Set (Surface L)}
    (hd : MeasurableSet D) :
    (countTransition μ n π).real D ≤
      (countTransition μ n τ).real D + (1-resetChance L μ g)^(n/(2*L)) := by
  let Q := (π.prod τ).prod (streamLaw L μ)
  let f := Prod.map (Prod.fst : Surface L × Surface L → _) (id : Stream L → _)
  let k := Prod.map (Prod.snd : Surface L × Surface L → _) (id : Stream L → _)
  have mp : MeasurePreserving f Q (π.prod (streamLaw L μ)) :=
    measurePreserving_fst.prod (MeasurePreserving.id _)
  have mt : MeasurePreserving k Q (τ.prod (streamLaw L μ)) :=
    measurePreserving_snd.prod (MeasurePreserving.id _)
  let A := f ⁻¹' (evolve n ⁻¹' D)
  let B := k ⁻¹' (evolve n ⁻¹' D)
  let C := (Prod.snd : (Surface L × Surface L) × Stream L → _) ⁻¹' noReset L g n
  have he : A ≤ᵐ[Q] B ∪ C := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (forget ha hg hm n)] with p hr ha'
    by_cases h : p.2 ∈ noReset L g n
    · exact Or.inr h
    left
    change evolve n (p.1.2,p.2) ∈ D
    rw [hr h p.1.2 p.1.1]
    exact ha'
  have hu : Q.real A ≤ Q.real B + Q.real C :=
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae he)).trans
      (measureReal_union_le _ _)
  have eq₁ : Q.real A = (countTransition μ n π).real D := by
    rw [countTransition,map_measureReal_apply (evolve_meas n) hd, ← mp.map_eq,
      map_measureReal_apply mp.measurable ((evolve_meas n) hd)]
  have eq₂ : Q.real B = (countTransition μ n τ).real D := by
    rw [countTransition,map_measureReal_apply (evolve_meas n) hd, ← mt.map_eq,
      map_measureReal_apply mt.measurable ((evolve_meas n) hd)]
  have eq₃ : Q.real C = (streamLaw L μ).real (noReset L g n) := by
    have ms : MeasurePreserving Prod.snd Q (streamLaw L μ) := measurePreserving_snd
    rw [← ms.map_eq,map_measureReal_apply ms.measurable (noReset_meas _ _ _)]
  rwa [eq₁,eq₂,eq₃,noReset_mass ha hg hm n] at hu

end TetrominoDeposition.Ring
