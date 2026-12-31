/-
Le Chen. Existence of a common velocity across marked spaces via, and the corresponding ∃ v B
form of the stage 0 scale conclusion. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PhysicalScaleBounds
public import TetrominoDeposition.Cell.VelocityLaw

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace TetrominoDeposition.Cell

open Graphical Shells.Variables

universe u

namespace PhysicalScale

/-- There is a velocity function shared by every marked space at fraction α in universe u (using
one marked space supplied by bits_exist). -/
lemma exists_commonVelocityOn (α : unitInterval) :
    ∃ v : ℝ → ℝ, CommonVelocityOn.{u} α v := by
  obtain ⟨S, mS, P, hP, N, M, hM⟩ := bits_exist.{u} α
  refine ⟨velocity P N (marks ∘ M), ?_⟩
  intro Ω mΩ P' iP' N' M' hM'
  funext x
  exact (velocityLaw α S P N M Ω P' N' M' hM hM' .output x).symm

/-- Stage 0 scale for a named velocity with strict speed gain. -/
lemma exists_invScale_of_commonVelocity {v : ℝ → ℝ}
    (hv_props : ConvexOn ℝ Set.univ v ∧
      ∀ x y : ℝ, |v x - v y| ≤ 96 * Real.exp 1 * |x - y|)
    (hpos : StrictSpeedGain v) :
    ∃ B : ℝ → ℝ, PhysicalScaleProps v B :=
  ⟨invScale v, invScale_props hv_props.1 (kappa_continuous hv_props.2) hpos⟩

/-- The ∃ v B form requested for downstream use once strictness at zero holds
for one (hence every) common velocity. -/
theorem physicalScale_exists_pair {α : unitInterval} (_hα : 0 < (α : ℝ))
    (h : ∃ v : ℝ → ℝ, CommonVelocityOn.{u} α v ∧ StrictSpeedGain v) :
    ∃ v B : ℝ → ℝ, CommonVelocityOn.{u} α v ∧ PhysicalScaleProps v B := by
  obtain ⟨v, hv, hpos⟩ := h
  obtain ⟨B, hB⟩ := exists_invScale_of_commonVelocity (commonVelocity_props (α := α) hv) hpos
  exact ⟨v, B, hv, hB⟩

end PhysicalScale

end TetrominoDeposition.Cell
