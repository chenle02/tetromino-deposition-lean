/-
Le Chen. Integrating a site-dependent bound through a deterministic cut. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.RealPartition
public import TetrominoDeposition.Ages.ClockCut
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {Z : Ω → ℤ} {g : ℤ → ℝ} {t : ℝ} {A : ℤ → Set Ω} {D : Set Ω}

lemma site_cost_sum (hz : AEMeasurable Z X.law)
    (hi : Integrable (fun ω => g (Z ω)) X.law) :
    HasSum (fun i => X.law.real {ω | Z ω = i} * g i)
      (∫ ω, g (Z ω) ∂X.law) := by
  have hm : Measurable g := measurable_of_countable g
  have hg : Integrable g (X.law.map Z) :=
    (integrable_map_measure hm.aestronglyMeasurable hz).mpr hi
  have hs : HasSum (fun i => (X.law.map Z).real {i} * g i)
      (∫ i, g i ∂X.law.map Z) := by
    rw [← Measure.sum_smul_dirac (X.law.map Z)] at hg
    simpa only [integral_smul_measure,integral_dirac,Measure.sum_smul_dirac,
      measureReal_def,smul_eq_mul] using hasSum_integral_measure hg
  rw [integral_map hz hm.aestronglyMeasurable] at hs
  simpa only [measureReal_def,Measure.map_apply_of_aemeasurable hz (measurableSet_singleton _),
    show ∀ i, Z ⁻¹' {i} = {ω | Z ω = i} from fun _ => rfl] using hs

lemma picked_cost (h : LineInput.{v}) (hz : AEMeasurable Z X.law)
    (hs : ∀ i, X.Reads (X.future t) {ω | Z ω = i})
    (ha : ∀ i, X.Reads (X.past t) (A i))
    (hd : ∀ᵐ ω ∂X.law, ω ∈ D → ω ∈ A (Z ω))
    (hi : Integrable (fun ω => g (Z ω)) X.law)
    (hp : ∀ i, X.law.real (A i) ≤ g i) :
    X.law.real D ≤ ∫ ω, g (Z ω) ∂X.law := by
  refine real_cover (A := fun i => A i ∩ {ω | Z ω = i}) ?_ ?_ (site_cost_sum hz hi)
  · filter_upwards [hd] with ω hω h'
    exact ⟨_,hω h',rfl⟩
  intro i
  rw [(ha i).indep (hs i) (X.clock_cut h t).2.2,mul_comm]
  exact mul_le_mul_of_nonneg_left (hp i) measureReal_nonneg

end Diagram

end TetrominoDeposition.Ages
