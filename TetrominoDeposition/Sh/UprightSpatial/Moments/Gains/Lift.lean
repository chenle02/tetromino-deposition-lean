/-
Le Chen. I8b. Book, Chapter 20. Adapted from SQ1 Q9, Sh/Spatial/Gains/Lift.lean.
-/
module
public import TetrominoDeposition.Sh.UprightSpatial.Moments.Parts

public import TetrominoDeposition.Sh.UprightSpatial.Moments.Gains.CountSum

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.UprightSpatial.Moments.Gains

open Upright
open Upright.Spatial (sites count)
open Positions
open Graphical

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The expected number of retained sites on the contact event at one cut. -/
def M (t s : Time) (n : ℕ) (a : ℤ) (h : ℝ) (P : Measure Ω) (N : Ω → Counts) : ℝ≥0∞ :=
  ∫⁻ ω, {z | contact (N z) t s n a h}.indicator
    (fun z => (near (N z) t s n a h : ℝ≥0∞)) ω ∂P

private def agg (p : ℕ) (μ : Measure ℝ) (g : ℤ → ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' a, weight p a * ∫⁻ r, g a r ∂μ

private lemma agg_add {p : ℕ} {μ : Measure ℝ} {f g : ℤ → ℝ → ℝ≥0∞}
    (hf : ∀ a, AEMeasurable (f a) μ) :
    agg p μ (fun a r => f a r + g a r) = agg p μ f + agg p μ g := by
  unfold agg
  rw [← tsum_add]
  refine tsum_congr fun a => ?_
  rw [lintegral_add_left' (hf a), mul_add]

private lemma agg_mul {p : ℕ} {μ : Measure ℝ} {f : ℤ → ℝ → ℝ≥0∞}
    (k : ℝ≥0∞) (hf : ∀ a, AEMeasurable (f a) μ) :
    agg p μ (fun a r => k * f a r) = k * agg p μ f := by
  unfold agg
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun a => ?_
  rw [lintegral_const_mul'' _ (hf a), mul_left_comm]

private lemma agg_sum {p : ℕ} {μ : Measure ℝ} {f : ℕ → ℤ → ℝ → ℝ≥0∞}
    (hf : ∀ i a, AEMeasurable (f i a) μ) :
    agg p μ (fun a r => ∑' i, f i a r) = ∑' i, agg p μ (f i) := by
  unfold agg
  calc
    _ = ∑' a : ℤ, ∑' i : ℕ, weight p a * ∫⁻ r, f i a r ∂μ := by
      refine tsum_congr fun a => ?_
      rw [lintegral_tsum (fun i => hf i a), ENNReal.tsum_mul_left]
    _ = _ := tsum_comm

variable {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts}

/-- The cutwise inequality suffices. Only its majorants need to be
measurable for the exchanges of nonnegative sums and integrals. -/
lemma lift (hc : Clocks P N) (t : Time) (n p : ℕ) (f : ℤ → ℝ → ℝ≥0∞)
    (J c D lam : ℝ)
    (hf : ∀ a, ∀ r ∈ Ioc (0 : ℝ) (t : ℝ),
      f a r ≤ 32 * M t r.toNNReal n a 32 P N +
        32 * ∑' m : ℕ, (2:ℝ≥0∞)^m * ∑' j : ℕ,
          if 32 * (2:ℝ)^m ≤ D * 2^j then
            ENNReal.ofReal (J * Real.exp (-c * ((2:ℝ)^j)^(1-lam/2))) *
              M t r.toNNReal n a (D * 2^j) P N else 0) :
    (∑' a, weight p a * ∫⁻ r in Ioc (0 : ℝ) (t : ℝ), f a r) ≤
      32 * positions P N t n p 32 +
        32 * ∑' m : ℕ, (2:ℝ≥0∞)^m * ∑' j : ℕ,
          if 32 * (2:ℝ)^m ≤ D * 2^j then
            ENNReal.ofReal (J * Real.exp (-c * ((2:ℝ)^j)^(1-lam/2))) *
              positions P N t n p (D * 2^j) else 0 := by
  let μ := volume.restrict (Ioc (0 : ℝ) (t : ℝ))
  let V := fun (h : ℝ) (a : ℤ) (r : ℝ) => M t r.toNNReal n a h P N
  have mv (h : ℝ) (a : ℤ) : AEMeasurable (V h a) μ := mean_near_ae hc t n a h
  have pos (h : ℝ) : agg p μ (V h) = positions P N t n p h := rfl
  let B := fun m j : ℕ => if 32 * (2:ℝ)^m ≤ D * 2^j then
    ENNReal.ofReal (J * Real.exp (-c * ((2:ℝ)^j)^(1-lam/2))) else 0
  let L := fun (m j : ℕ) (a : ℤ) (r : ℝ) => B m j * V (D * 2^j) a r
  have ml (m j : ℕ) (a : ℤ) : AEMeasurable (L m j a) μ :=
    (mv (D * 2^j) a).const_mul (B m j)
  let U := fun (m : ℕ) (a : ℤ) (r : ℝ) => ∑' j, L m j a r
  have mu' (m : ℕ) (a : ℤ) : AEMeasurable (U m a) μ :=
    AEMeasurable.tsum fun j => ml m j a
  let W := fun (m : ℕ) (a : ℤ) (r : ℝ) => (2:ℝ≥0∞)^m * U m a r
  have mw (m : ℕ) (a : ℤ) : AEMeasurable (W m a) μ :=
    (mu' m a).const_mul ((2:ℝ≥0∞)^m)
  let Y := fun (a : ℤ) (r : ℝ) => ∑' m, W m a r
  have my (a : ℤ) : AEMeasurable (Y a) μ := AEMeasurable.tsum fun m => mw m a
  refine le_trans (b := agg p μ (fun a r => 32 * V 32 a r + 32 * Y a r)) ?_ (le_of_eq ?_)
  · unfold agg
    refine tsum_le_tsum fun a => mul_le_mul_right ?_ _
    refine setLIntegral_mono' measurableSet_Ioc fun r hr => ?_
    simpa only [Y, W, U, L, B, V, ite_mul, zero_mul] using hf a r hr
  · have hY : agg p μ Y = ∑' m, agg p μ (W m) := agg_sum mw
    rw [agg_add (f := fun a r => 32 * V 32 a r) (g := fun a r => 32 * Y a r)
          (fun a => (mv 32 a).const_mul _), agg_mul 32 (mv 32), agg_mul 32 my, pos, hY]
    refine congrArg (fun u : ℝ≥0∞ => 32 * positions P N t n p 32 + 32 * u)
      (tsum_congr fun m => ?_)
    have hm : agg p μ (W m) = (2:ℝ≥0∞)^m * agg p μ (U m) := agg_mul _ (mu' m)
    have hu : agg p μ (U m) = ∑' j, agg p μ (L m j) := agg_sum (ml m)
    rw [hm, hu]
    refine congrArg (fun u : ℝ≥0∞ => 2^m * u) (tsum_congr fun j => ?_)
    have hj : agg p μ (L m j) = B m j * agg p μ (V (D * 2^j)) :=
      agg_mul _ (mv (D * 2^j))
    rw [hj, pos]
    simp only [B, ite_mul, zero_mul]

end TetrominoDeposition.Sh.UprightSpatial.Moments.Gains
