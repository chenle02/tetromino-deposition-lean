/-
Le Chen. T:sh-order. Power of the cumulative time on a fixed record. Book,
Chapter 20 (E:sh-contacts-10). Split by the order of two times to avoid choosing a derivative
on a null set.
-/
module

public import TetrominoDeposition.Sh.AnchorContactsTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Contacts

open Graphical

namespace Cumulative

lemma tail_measurable (μ : Measure ℝ) : Measurable (fun r : ℝ => μ (Ioi r)) :=
  Antitone.measurable fun _ _ h => measure_mono (Ioi_subset_Ioi h)

/-- Split the second time according to which of the two times is earlier.
The time carrying f is the larger one on the second triangle. -/
lemma triangles (μ : Measure ℝ) [SFinite μ] [NullSingletonClass μ]
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    μ univ * (∫⁻ x, f x ∂μ) =
      (∫⁻ x, μ (Ioi x) * f x ∂μ) + ∫⁻ y, ∫⁻ x in Ioi y, f x ∂μ ∂μ := by
  have split (x : ℝ) : μ univ = μ (Ioi x) + μ (Iio x) := by
    rw [measure_congr (Iio_ae_eq_Iic (μ := μ) (a := x)), ← compl_Ioi]
    exact (measure_add_measure_compl measurableSet_Ioi).symm
  have swap : (∫⁻ x, μ (Iio x) * f x ∂μ) = ∫⁻ y, ∫⁻ x in Ioi y, f x ∂μ ∂μ := by
    let g := fun x y : ℝ => (Iio x).indicator (fun _ => f x) y
    have hmeas : Measurable (Function.uncurry g) := by
      exact (hf.comp measurable_fst).indicator
        (measurableSet_lt (measurable_snd (α := ℝ) (β := ℝ)) measurable_fst)
    have first (x : ℝ) : (∫⁻ y, g x y ∂μ) = μ (Iio x) * f x := by
      rw [mul_comm]
      exact lintegral_indicator_const measurableSet_Iio _
    have second (y : ℝ) : (∫⁻ x, g x y ∂μ) = ∫⁻ x in Ioi y, f x ∂μ := by
      rw [← lintegral_indicator measurableSet_Ioi]
      rfl
    have eq := lintegral_lintegral_swap (μ := μ) (ν := μ) (f := g) hmeas.aemeasurable
    simpa only [first, second] using eq
  rw [← swap, ← lintegral_add_left (f := fun x => μ (Ioi x) * f x) ((tail_measurable μ).mul hf), ← lintegral_const_mul _ hf]
  apply lintegral_congr
  intro x
  rw [split x, add_mul]

/-- The pathwise power identity for an arbitrary cumulative measure on
physical cut times. The strict upper tail excludes the current time. -/
lemma power (μ : Measure ℝ) [SFinite μ] [NullSingletonClass μ] (k : ℕ) :
    μ univ ^ (k + 1) = (↑(k + 1) : ℝ≥0∞) * ∫⁻ r, μ (Ioi r) ^ k ∂μ := by
  induction k generalizing μ with
  | zero => simp
  | succ k ih =>
    have hf : Measurable (fun x : ℝ => μ (Ioi x) ^ k) := (tail_measurable μ).pow_const k
    have inner (r : ℝ) : μ (Ioi r) ^ (k + 1) =
        (↑(k + 1) : ℝ≥0∞) * ∫⁻ x in Ioi r, μ (Ioi x) ^ k ∂μ := by
      have H := ih (μ.restrict (Ioi r))
      rw [Measure.restrict_apply_univ] at H
      refine H.trans (congrArg (_ * ·) (setLIntegral_congr_fun measurableSet_Ioi ?_))
      intro x hx
      dsimp only
      rw [Measure.restrict_apply measurableSet_Ioi, inter_eq_self_of_subset_left
        (Ioi_subset_Ioi (le_of_lt hx))]
    have e : (↑(k + 1) : ℝ≥0∞) * (∫⁻ r, ∫⁻ x in Ioi r, μ (Ioi x) ^ k ∂μ ∂μ) =
        ∫⁻ r, μ (Ioi r) ^ (k + 1) ∂μ := by
      rw [← lintegral_const_mul' _ _ (by simp)]
      exact lintegral_congr fun r => (inner r).symm
    rw [pow_succ' _ (k + 1), ih μ, mul_left_comm, triangles μ hf, mul_add, e]
    simp only [← pow_succ', Nat.cast_succ]
    ring

end Cumulative

end TetrominoDeposition.Sh.Contacts
