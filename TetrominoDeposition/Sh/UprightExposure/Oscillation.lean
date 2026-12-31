/-
Le Chen. I10i V.1. Book, Chapter 20. Adapts Shells.SelectedInputs.BaseLaw for upright
payments.
-/
module

public import TetrominoDeposition.Sh.UprightExposure.Mean

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Upright.Trace

open Shells
open Shells.Variables (Scales)
open Cell (AxisZ)
open Diameter (slab)

open Graphical (Counts Clocks Time)
universe u

/-- The window of the oscillation estimate, read from the stored pair. -/
def baseOsc (G : ℤ → AxisZ → ℝ) (m : ℕ) (i : ℤ) (X : AxisZ) : ℝ :=
  Gaussian.oscillation m i fun j => G j X

lemma baseOsc_meas {G : ℤ → AxisZ → ℝ} (mg : ∀ j, Measurable (G j)) (m : ℕ) (i : ℤ) : Measurable (baseOsc G m i) := by
  have e : baseOsc G m i = (Gaussian.radius m).sup'
      ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      (fun j X => |G (i+j) X - G i X|) := by
    funext X
    simp only [baseOsc, Gaussian.oscillation]
    exact (Finset.sup'_apply (C := fun _ : AxisZ => ℝ) _
      (fun j X => |G (i+j) X - G i X|) X).symm
  rw [e]
  exact Finset.measurable_sup' _ fun j _ =>
    (continuous_abs.measurable.comp ((mg (i+j)).sub (mg i)) :
      Measurable fun X => |G (i+j) X - G i X|)

lemma baseOsc_bound (G : ℤ → AxisZ → ℝ) {m : ℕ} {i j : ℤ} (hj : j ∈ siteWindow i m) (X : AxisZ) :
    |G j X - G i X| ≤ baseOsc G m i X := by
  have h : |(j:ℝ) - i| ≤ m := hj
  rw [abs_le] at h
  have h1 : ((i - m : ℤ) : ℝ) ≤ j := by push_cast; linarith [h.1]
  have h2 : (j:ℝ) ≤ ((i + m : ℤ) : ℝ) := by push_cast; linarith [h.2]
  exact Cell.SpatialOscillation.inside (fun j => G j X)
    (Int.cast_le.mp h1) (Int.cast_le.mp h2)

lemma oscillation (hm : FlatMoments.{u}) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ t : Time, 1 ≤ (t:ℝ) →
      ∀ f : Ω → AxisZ, Measurable f → ∀ G : ℤ → AxisZ → ℝ, (∀ j, Measurable (G j)) →
      (∀ᵐ ω ∂P, ∀ j, G j (f ω) = field N t 0 j ω) →
      Selected.Oscillation (P.map f) G C := by
  obtain ⟨K,hK⟩ := spatial hm
  obtain ⟨C,hC,h⟩ := Cell.spatialOscillation.{u}.1 K 1 le_rfl
  refine ⟨C,hC,?_⟩
  intro Ω _ P _ N hn t ht f mf G mg he i m h₁
  have ho := h Ω P _ (hK Ω P N hn t ht) m h₁ i
  let O : Ω → ℝ := fun ω => Gaussian.oscillation m i fun j => field N t 0 j ω
  have habs : (fun ω => |O ω| ^ (1:ℝ)) = O := by
    funext ω
    rw [Real.rpow_one,abs_of_nonneg (Cell.SpatialOscillation.osc_pos m i _)]
  obtain ⟨_,hi,hb⟩ := ho
  rw [habs] at hi hb
  rw [Real.rpow_one] at hb
  have hae : baseOsc G m i ∘ f =ᵐ[P] O := by
    filter_upwards [he] with ω hω
    exact congrArg (Gaussian.oscillation m i) (funext hω)
  have hz := (baseOsc_meas mg m i).aestronglyMeasurable (μ := P.map f)
  refine ⟨_,(integrable_map_measure hz mf.aemeasurable).mpr (hi.congr hae.symm),?_,
    ae_of_all _ fun X j hj => baseOsc_bound G hj X⟩
  rw [integral_map mf.aemeasurable hz]
  exact (integral_congr_ae hae).trans_le hb

end TetrominoDeposition.Sh.Upright.Trace
