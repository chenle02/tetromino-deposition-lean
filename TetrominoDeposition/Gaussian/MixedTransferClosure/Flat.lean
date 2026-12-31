/-
Le Chen. Spatial moments for the physical flat field. G03, Chapter 16.
-/
module

public import TetrominoDeposition.Gaussian.MixedTransferClosure.Fourth
public import TetrominoDeposition.Cell.SpatialOscillationClosure
public import TetrominoDeposition.Cell.FixedVarianceSites

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Gaussian.Transfer

open Graphical Cell

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

/-- The flat output scores seen by the stationary comparison, in physical units. -/
def flat (X : Ages.Diagram Ω) (r : Time) (ω : Ω) (i : ℤ) :=
  scoreFromZero X.N (marks ∘ X.B) .output 0 i r ω

lemma flat_bond (X : Ages.Diagram Ω) (r : Time) (ω : Ω) (i : ℤ) :
    bond (scores (X.N ω) (marks (X.B ω))) (initialWindow r) 0 i =
      flat X r ω (i+1) - flat X r ω i := by
  unfold bond
  rw [add_zero]
  rfl

lemma flat_measurable (X : Ages.Diagram Ω) (r : Time) :
    AEMeasurable (flat X r) X.law :=
  AEMeasurable.of_eval fun i =>
    (FixedVariance.site_integrable X.clocks r i).aemeasurable

lemma flat_fourth {α : unitInterval} (hmom : FlatSpatialMoments.{u} α) :
    ∃ L : ℝ, 0 < L ∧ Ages.AtFraction.{u} α fun X =>
      ∀ r : Time, 1 ≤ (r : ℝ) → ∀ m : ℕ, 1 ≤ m → Fourth X.law (flat X r) m L := by
  obtain ⟨K, hk⟩ := hmom
  obtain ⟨L, hL, h⟩ := spatialOscillation.{u}.1 K 4 (by norm_num)
  refine ⟨L, hL, ?_⟩
  intro Γ _ X hx r hr m hm
  have hsp : SpatialMoments X.law (flat X r) K :=
    hk Γ X.law X.N X.B (hx ▸ X.clocks) r hr
  obtain ⟨_, hi, hb⟩ := h Γ X.law (flat X r) hsp m hm 0
  have hs : Real.sqrt m ^ 4 = (m : ℝ)^2 := by
    rw [show 4 = 2 * 2 by decide, pow_mul, Real.sq_sqrt (by positivity)]
  simp only [abs_of_nonneg (SpatialOscillation.osc_pos _ _ _), Real.rpow_ofNat, hs] at hi hb
  exact ⟨flat_measurable X r, hi, hb⟩

end TetrominoDeposition.Gaussian.Transfer
