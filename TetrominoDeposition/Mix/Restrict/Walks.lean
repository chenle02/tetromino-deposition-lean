/-
Le Chen. Gaussian walks with variance at most D₊ have common moment
constants. The dyadic bound of the base takes the moments of one normal step, which increase
with the variance. Book, first line of the proof of L:mix-local.
-/
module

public import TetrominoDeposition.Mix.RestrictTarget
public import TetrominoDeposition.Cell.SpatialOscillationClosure
public import TetrominoDeposition.Gaussian.CommonMoments

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TetrominoDeposition.Mix.Restrict

open Graphical (Profile)
open Cell.SpatialOscillation (osc_pos walkMoment walk_moments)
open Endgame (Moment)

/-- (√m)^q = m^(q/2). -/
lemma sqrt_half (m : ℕ) (q : ℝ) : Real.sqrt m ^ q = (m:ℝ) ^ (q/2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg m)]
  congr 1
  ring

/-- One set of constants serves all laws whose increments have the moments K. -/
theorem rough_of_moments (K : ℕ → ℝ) : ∃ U : ℕ → ℝ, ∀ (μ : Gaussian.Law)
    [IsProbabilityMeasure μ], Cell.SpatialMoments μ id K → RoughBy U μ := by
  have hC (q : ℕ) (hq : 1 ≤ q) := Cell.spatialOscillation.{0}.1 K q (by exact_mod_cast hq)
  refine ⟨fun q => if hq : 1 ≤ q then (hC q hq).choose else 0, fun μ _ hμ q m y hq hm => ?_⟩
  obtain ⟨-, h⟩ := (hC q hq).choose_spec
  obtain ⟨-, h1, h2⟩ := h (Profile ℝ) μ _ hμ m hm y
  simp only [id_eq, Real.rpow_natCast, abs_of_nonneg (osc_pos _ _ _)] at h1 h2
  rw [← Real.rpow_natCast, sqrt_half] at h2
  simp only [dite_eq_left hq]
  exact ⟨h1, h2⟩

/-- **The walks of G2**: the constants depend on the largest variance only. -/
theorem walkRough : WalkRough := by
  intro hi
  obtain ⟨U, hU⟩ := rough_of_moments (walkMoment hi)
  refine ⟨U, fun D hD ν _ hν => hU ν fun p hp y m hm => ?_⟩
  obtain ⟨h1, h2, h3⟩ := walk_moments hν p hp y m hm
  exact ⟨h1, h2, h3.trans (mul_le_mul_of_nonneg_right (Gaussian.gauss_abs_mono hD p)
    (Real.rpow_nonneg (Real.sqrt_nonneg _) _))⟩

end TetrominoDeposition.Mix.Restrict
