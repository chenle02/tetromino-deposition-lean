/-
Le Chen. I8b. Book, Chapter 20. Adapted from SQ1 Q9, Sh/Spatial/Pair/Integrate.lean.
-/
module
public import TetrominoDeposition.Sh.UprightSpatial.Moments.Parts

public import TetrominoDeposition.Sh.UprightSpatial.Moments.Pair.EndTime
public import TetrominoDeposition.Sh.UprightSpatial.Moments.Pair.Cost
public import TetrominoDeposition.Cell.PairedContactsAbsorb

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Sh.UprightSpatial.Moments.PairBound

open Upright
open Upright.Spatial (sites count)
open Positions
open Graphical
universe u

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N : Ω → Counts} {t s : Time} {n d : ℕ} {a i : ℤ} {h : ℝ}

open Cell.FixedCount (tail)

private lemma sum_loss {J D c om h : ℝ} (hJ : 1 ≤ J) (F : ℝ → ℝ≥0∞) :
    ∑' j, loss J D c om h j * F (D*2^j) = tail F J D c (1-om) h := by
  rw [tail,← ENNReal.tsum_mul_left]
  refine tsum_congr fun j => ?_
  by_cases hj : h ≤ D * 2^j
  · simp only [loss,hj,↓reduceIte]
    rw [ENNReal.ofReal_mul (by linarith : 0 ≤ J),mul_assoc,
      Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast]
  · simp [loss,hj]

/-- Integrate the late estimate after extending its two majorants to
all cut times. The short interval needs no measurable choice of a site. -/
lemma integrate (hc : Clocks μ N) (t : Time) (n p : ℕ) {X L H J D c om : ℝ}
    (hJ : 1 ≤ J)
    (step : ∀ s : Time, 0 < s → s ≤ t → X < (s:ℝ) → ∀ a : ℤ,
      Gains.M t s n a h μ N ≤ ENNReal.ofReal L * μ {x | contact (N x) t s n a H} +
        ∑' j, loss J D c om h j * Gains.M t s n a (D*2^j) μ N) :
    positions μ N t n p h ≤ early μ N t n p h X +
      (ENNReal.ofReal L * duration μ N t n p H +
       tail (positions μ N t n p) J D c (1-om) h) := by
  let ν := volume.restrict (Ioc (0:ℝ) (t:ℝ))
  let V := fun (b : ℝ) (a : ℤ) (r : ℝ) => Gains.M t r.toNNReal n a b μ N
  let E := fun (a : ℤ) => (Ioc (0:ℝ) X).indicator (V h a)
  let D₁ := fun (a : ℤ) (r : ℝ) => μ {x | contact (N x) t r.toNNReal n a H}
  let B := loss J D c om h
  let W := fun (j : ℕ) (a : ℤ) (r : ℝ) => B j * V (D*2^j) a r
  have mV (b a) : AEMeasurable (V b a) ν := Gains.mean_near_ae hc t n a b
  have mE (a) : AEMeasurable (E a) ν := (mV _ a).indicator measurableSet_Ioc
  have mW (j a) : AEMeasurable (W j a) ν := (mV _ a).const_mul _
  have row (a : ℤ) : weight p a * ∫⁻ r, V h a r ∂ν ≤
      weight p a * ∫⁻ r, E a r ∂ν +
      (ENNReal.ofReal L * (weight p a * ∫⁻ r, D₁ a r ∂ν) +
        ∑' j, B j * (weight p a * ∫⁻ r, V (D*2^j) a r ∂ν)) := by
    refine le_trans (b := weight p a * ∫⁻ r, E a r +
      (ENNReal.ofReal L * D₁ a r + ∑' j, W j a r) ∂ν) (mul_le_mul_right ?_ _) ?_
    · refine setLIntegral_mono' measurableSet_Ioc fun r hr => ?_
      rcases le_or_gt r X with hx|hx
      · exact (indicator_of_mem (show r ∈ Ioc (0:ℝ) X from ⟨hr.1,hx⟩) (V h a)).symm.trans_le
          (le_add_of_nonneg_right bot_le)
      · have hh' : X < (r.toNNReal:ℝ) := by rwa [Real.coe_toNNReal _ hr.1.le]
        exact (step _ (Real.toNNReal_pos.mpr hr.1) (Real.toNNReal_le_iff_le_coe.mpr hr.2)
          hh' a).trans (le_add_of_nonneg_left bot_le)
    · rw [lintegral_add_left' (mE a),
        lintegral_add_right' _ (AEMeasurable.tsum fun j => mW j a),
        lintegral_tsum fun j => mW j a,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        mul_add,mul_add,mul_left_comm (weight p a) (ENNReal.ofReal L),← ENNReal.tsum_mul_left]
      refine add_le_add le_rfl (add_le_add le_rfl (tsum_le_tsum fun j => ?_))
      unfold W
      rw [lintegral_const_mul'' _ (mV _ a),mul_left_comm]
  refine (tsum_le_tsum row).trans_eq ?_
  rw [tsum_add,tsum_add,ENNReal.tsum_mul_left,tsum_comm,← sum_loss hJ]
  refine congrArg (fun z => early μ N t n p h X +
    (ENNReal.ofReal L * duration μ N t n p H + z)) (tsum_congr fun j => ?_)
  rw [ENNReal.tsum_mul_left]
  rfl

end TetrominoDeposition.Sh.UprightSpatial.Moments.PairBound
