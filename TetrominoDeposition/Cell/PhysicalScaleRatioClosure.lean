/-
Le Chen. Closure of S1 stage 1 lower power ratio on a given B, plus the corollary at stage 0's
exact inverse scale B = PhysicalScale.invScale v (with S.B = B for 8D). Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PhysicalScaleRatioIterate
public import TetrominoDeposition.Cell.PhysicalScaleCommon

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology

namespace TetrominoDeposition.Cell

open Graphical Endgame

universe u

/-- S1 stage 1: lower power ratio of B from FixedTailBounds and ScaleShortfallInput. -/
theorem physicalScaleLowerRatio : PhysicalScaleLowerRatio.{u} := by
  intro α hα v Bf hPB hFB hSS
  obtain ⟨hBpos, hcont, hmono, htend, hinv, hsqrt⟩ := hPB
  obtain ⟨S, mS, P, hP, N, M, hM⟩ := bits_exist.{u} α
  let _ := mS
  let _ := hP
  obtain ⟨J, hJ, t₂, ht₂, hdbl⟩ :=
    PhysicalScaleRatio.doubling_of_inputs (α := α) (v := v) (Bf := Bf)
      (N := N) (M := M) hM hBpos hmono hFB hSS
  exact PhysicalScaleRatio.lower_ratio_of_doubling hBpos hmono hJ ht₂ hdbl

/-- Lower power ratio at the exact stage 0 inverse scale `B = PhysicalScale.invScale v`.
The ratio constants `a, c, t₀` are independent of the realization space. -/
theorem invScale_lower_power_ratio {α : unitInterval} (hα : 0 < (α : ℝ)) {v : ℝ → ℝ}
    (hv_props : ConvexOn ℝ Set.univ v ∧
      ∀ x y : ℝ, |v x - v y| ≤ 96 * Real.exp 1 * |x - y|)
    (hsg : StrictSpeedGain v)
    (hFB : FixedTailBounds.{u} α v (PhysicalScale.invScale v))
    (hSS : ScaleShortfallInput.{u} α v (PhysicalScale.invScale v)) :
    ∃ a c t₀ : ℝ, 0 < a ∧ 0 < c ∧ 1 ≤ t₀ ∧
      ∀ s t : ℝ, t₀ ≤ s → s ≤ t →
        c * (t / s) ^ a ≤ PhysicalScale.invScale v t / PhysicalScale.invScale v s := by
  have hPB : PhysicalScaleProps v (PhysicalScale.invScale v) :=
    PhysicalScale.invScale_props hv_props.1 (PhysicalScale.kappa_continuous hv_props.2) hsg
  exact physicalScaleLowerRatio α hα v (PhysicalScale.invScale v) hPB hFB hSS

end TetrominoDeposition.Cell
