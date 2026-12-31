/-
Le Chen. T:sh-order, I9c. Shift the increments of I8d and bound their moments. Book,
Chapter 20. Adapted from SQ1 Q11 Duration/GradientIncrement.lean for the upright bar.
-/
module

public import TetrominoDeposition.Sh.UprightInverse.Search.GradientShift
public import TetrominoDeposition.Cell.SpatialOscillationTarget
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Sh.Upright.Inverse.Search

open Graphical

universe u

/-- The moment constant is the q-th power of the norm constant. -/
lemma norm_to_moment {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {q k r : ℝ} (hq : 0 < q) (hk : 0 ≤ k)
    (hr : 0 ≤ r) (hx : MemLp X (ENNReal.ofReal q) P)
    (hu : lpNorm X (ENNReal.ofReal q) P ≤ k * r) :
    Endgame.Moment P X q (k^q) r := by
  have he := (ENNReal.ofReal_pos.mpr hq).ne'
  refine ⟨hx.aestronglyMeasurable.aemeasurable, ?_, ?_⟩
  · simpa only [ENNReal.toReal_ofReal hq.le, Real.norm_eq_abs] using
      hx.integrable_norm_rpow he ENNReal.ofReal_ne_top
  · have hn : 0 ≤ ∫ ω, ‖X ω‖ ^ q ∂P :=
      integral_nonneg fun ω => Real.rpow_nonneg (norm_nonneg _) _
    have h := Real.rpow_le_rpow lpNorm_nonneg hu hq.le
    rw [lpNorm_eq_integral_norm_rpow_toReal he ENNReal.ofReal_ne_top
      hx.aestronglyMeasurable, ENNReal.toReal_ofReal hq.le,
      Real.rpow_inv_rpow hn hq.ne', Real.mul_rpow hk hr] at h
    simpa only [Real.norm_eq_abs] using h

/-- Translate both endpoints on the same clocks. The constant is uniform in
the clock space, age, left endpoint and distance. -/
lemma increment_moment (h : FlatMoments.{u}) (q : ℝ) (hq : 1 ≤ q) :
    ∃ K : ℝ, ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ t : Time, 0 < t → ∀ y : ℤ, ∀ m : ℕ, 1 ≤ m →
        Endgame.Moment P (fun ω => field N t 0 (y + m) ω - field N t 0 y ω)
          q K (Real.sqrt m) := by
  obtain ⟨k,hk,hflat⟩ := h q hq
  refine ⟨k^q, ?_⟩
  intro Ω _ P _ N hN t ht y m hm
  have hd : IdentDistrib
      (fun ω => field N t 0 ((m : ℤ) + y) ω - field N t 0 (0 + y) ω)
      (fun ω => field N t 0 m ω - field N t 0 0 ω) P P := by
    have hm' : Measurable (fun f : Profile ℝ => f m - f 0) :=
      (measurable_pi_apply (m : ℤ)).sub (measurable_pi_apply 0)
    exact (flat_profile_identDistrib hN t y).comp hm'
  rw [zero_add, add_comm (m : ℤ) y] at hd
  obtain ⟨hi,hu⟩ := hflat Ω P N hN t ht m hm
  refine norm_to_moment (one_pos.trans_le hq) hk.le (Real.sqrt_nonneg _)
    (hd.memLp_iff.mpr hi) ?_
  rw [← toReal_eLpNorm, hd.eLpNorm_eq, toReal_eLpNorm]
  exact hu

end TetrominoDeposition.Sh.Upright.Inverse.Search
