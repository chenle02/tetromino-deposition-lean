/-
Le Chen. The upper half of L:mix-profile. The moments of the increments
at all ages give the oscillation of the flat profile, and the capped oscillation is a
continuous test of finitely many sites, so the bound passes to every flat limit with the same
constant. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.ProfileTarget
public import TetrominoDeposition.Mix.EarlyMomentsClosure
public import TetrominoDeposition.Cell.SpatialOscillationClosure
public import TetrominoDeposition.Cell.StationaryMomentsUpper
public import TetrominoDeposition.Cell.CommonStationaryClosure
public import TetrominoDeposition.Ages.StationaryLimitTest

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix

open Graphical (Profile)
open Ages (Diagram)
open Cell.SpatialOscillation (osc_pos)

universe v

/-- The oscillation is a continuous function of the profile. -/
lemma osc_continuous (m : ℕ) (y : ℤ) : Continuous (Gaussian.oscillation m y) := by
  unfold Gaussian.oscillation
  exact Continuous.finset_sup'_apply _ fun i _ =>
    ((continuous_apply (y+i)).sub (continuous_apply y)).abs

/-- It reads finitely many sites. -/
lemma osc_local (m : ℕ) (y : ℤ) : ∃ J : Finset ℤ, ∀ P Q : Profile ℝ,
    EqOn P Q (J : Set ℤ) → Gaussian.oscillation m y P = Gaussian.oscillation m y Q := by
  refine ⟨insert y ((Gaussian.radius m).image (y + ·)), fun P Q h => ?_⟩
  refine Finset.sup'_congr _ rfl fun i hi => ?_
  have h1 : P y = Q y := h (Finset.mem_coe.2 (Finset.mem_insert_self _ _))
  have h2 : P (y+i) = Q (y+i) :=
    h (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem (y + ·) hi)))
  rw [h1, h2]

/-- Pinning does not change it. -/
lemma osc_repin (m : ℕ) (y : ℤ) (P : Profile ℝ) :
    Gaussian.oscillation m y (Ages.repin P) = Gaussian.oscillation m y P := by
  refine Finset.sup'_congr _ rfl fun i _ => ?_
  simp only [Ages.repin, sub_sub_sub_cancel_right]

/-- (√m)^q = m^(q/2), with a real exponent on the left. -/
lemma sqrt_pow_half (m q : ℕ) : Real.sqrt m ^ (q:ℝ) = (m:ℝ) ^ ((q:ℝ)/2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg m)]
  congr 1
  ring

/-- The increments of the flat profile at every age r ≥ 0, with constants common to all fractions:
L:mix-a5 for r ≥ α and the early ages for r ≤ α. -/
theorem all_ages (hs : UniformSpatialMoments.{v}) (he : UniformEarlyMoments.{v}) :
    ∃ K : ℕ → ℝ, ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (r : ℝ), 0 ≤ r →
      Cell.SpatialMoments X.law (fun ω i => X.score 0 r 0 i ω) K := by
  obtain ⟨L, hL⟩ := hs
  obtain ⟨L', hL'⟩ := he
  refine ⟨fun q => max (L q) (L' q), fun S _ X r hr p hp y m hm => ?_⟩
  have key : Integrable (fun ω => |X.score 0 r 0 y ω - X.score 0 r 0 (y+m) ω| ^ p) X.law ∧
      ∫ ω, |X.score 0 r 0 y ω - X.score 0 r 0 (y+m) ω| ^ p ∂X.law ≤
        max (L p) (L' p) * (m:ℝ) ^ ((p:ℝ)/2) := by
    have h0 : 0 ≤ (m:ℝ) ^ ((p:ℝ)/2) := by positivity
    rcases le_total (X.α:ℝ) r with h | h
    · obtain ⟨h1, h2⟩ := hL S X r h p y m (by omega) hm
      exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h0)⟩
    · obtain ⟨h1, h2⟩ := hL' S X r hr h p y m (by omega) hm
      exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h0)⟩
  refine ⟨(score_ae X r (y+m)).sub (score_ae X r y), ?_⟩
  simp only [Real.rpow_natCast, abs_sub_comm (X.score 0 r 0 (y+m) _)]
  rw [← Real.rpow_natCast, sqrt_pow_half]
  exact key

/-- Statement 1: E:mix-9, upper bound for the flat profile. -/
theorem flat_oscillation (hs : UniformSpatialMoments.{v}) (he : UniformEarlyMoments.{v}) :
    UniformFlatOscillation.{v} := by
  obtain ⟨K, hK⟩ := all_ages hs he
  have hC (q : ℕ) (hq : 1 ≤ q) := Cell.spatialOscillation.{v}.1 K q (by exact_mod_cast hq)
  refine ⟨fun q => if hq : 1 ≤ q then (hC q hq).choose else 0,
    fun S _ X r hr q m y hq hm => ?_⟩
  obtain ⟨-, h⟩ := (hC q hq).choose_spec
  obtain ⟨-, h1, h2⟩ := h S X.law _ (hK S X r hr) m hm y
  simp only [Real.rpow_natCast, abs_of_nonneg (osc_pos _ _ _)] at h1 h2
  rw [← Real.rpow_natCast, sqrt_pow_half] at h2
  simp only [dite_eq_left hq]
  exact ⟨h1, h2⟩

/-- Statement 2, from statement 1 with the same constants: E:mix-9, upper bound for Π. -/
theorem profile_of_flat (h : UniformFlatOscillation.{v}) : UniformProfileUpper.{v} := by
  obtain ⟨O, hO⟩ := h
  refine ⟨O, fun S _ X ν hν => ⟨(Cell.stationaryInputs.{v} S X).2 ν hν, fun q m y hq hm => ?_⟩⟩
  have : IsProbabilityMeasure ν := hν.1
  have hp (P : Profile ℝ) : 0 ≤ Gaussian.oscillation m y P ^ q := pow_nonneg (osc_pos m y P) q
  have hc := (osc_continuous m y).pow q
  refine Cell.StationaryMoments.remove_cap hc.measurable hp fun k => ?_
  refine Ages.Diagram.stationary_bounded hν
    (G := fun P => min (Gaussian.oscillation m y P ^ q) (k:ℝ))
    (hc.min continuous_const) ⟨k, fun P => ?_⟩ ?_ fun t ht => ?_
  · rw [abs_of_nonneg (le_min (hp P) (Nat.cast_nonneg k))]
    exact min_le_right _ _
  · obtain ⟨J, hJ⟩ := osc_local m y
    exact ⟨J, fun P Q hPQ => by simp only [hJ P Q hPQ]⟩
  · obtain ⟨h1, h2⟩ := hO S X t ht q m y hq hm
    refine le_trans (integral_mono_of_nonneg (.of_forall fun ω => le_min (hp _) (Nat.cast_nonneg k))
      h1 (.of_forall fun ω => ?_)) h2
    simp only [osc_repin]
    exact min_le_left _ _

/-- **The upper half of L:mix-profile.** -/
theorem profileUpperSupply : ProfileUpperSupply.{v} := fun hs he =>
  ⟨flat_oscillation hs he, profile_of_flat (flat_oscillation hs he)⟩

/-- The early ages are proved, so L:mix-a5 is the only input left. -/
theorem profile_upper_of_spatial (hs : UniformSpatialMoments.{v}) :
    UniformFlatOscillation.{v} ∧ UniformProfileUpper.{v} :=
  profileUpperSupply hs uniformEarlyMoments

end TetrominoDeposition.Mix
