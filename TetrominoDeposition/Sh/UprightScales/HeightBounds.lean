/-
Le Chen. T:sh-order, I4a, following SQ1 Q4. Bounds on the preliminary envelope at the
ends of the range. Book, Chapter 20. Compare Ages/Envelope. Adapted from
Sh/Scales/HeightBounds.lean for the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.Envelope
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh.UprightScales

open Graphical

variable {g : ℝ → ℝ} {L B h : Time → ℝ} {cap : ℝ} {T t : Time}

lemma height_lower (he : Upright.Scale.Envelope g L B h cap) (hT : 1 ≤ T) :
    (T : ℝ) ^ (1/8 : ℝ) ≤ B T := by
  have h₁ : 1 ≤ B 1 := (he 1 le_rfl).1
  have hs := lower_ratio he le_rfl hT
  rw [NNReal.coe_one, div_one] at hs
  exact hs.trans (div_le_self (zero_le_one.trans (he T hT).1) h₁)

lemma height_self (he : Upright.Scale.Envelope g L B h cap) (hT : 1 ≤ T) :
    1 + L T ≤ B T := by
  have hp : 0 < (T : ℝ) := zero_lt_one.trans_le (by exact_mod_cast hT)
  have hs := (he T hT).2.2.1.1 (mem_image_of_mem _ (show T ∈ Icc 1 T from ⟨hT, le_rfl⟩))
  simpa only [div_self hp.ne', Real.one_rpow, mul_one] using hs

lemma height_upper {K : ℝ} (hn : ∀ r, 0 ≤ L r)
    (hu : ∀ r : Time, 1 ≤ r → L r ≤ K * Real.sqrt r)
    (he : Upright.Scale.Envelope g L B h cap) (hT : 1 ≤ T) :
    B T ≤ (1 + K) * Real.sqrt T := by
  apply (he T hT).2.2.1.2
  rintro _ ⟨r, hr, rfl⟩
  have hr₁ : 1 ≤ (r : ℝ) := by exact_mod_cast hr.1
  have hr₀ := zero_lt_one.trans_le hr₁
  have hs : 1 + L r ≤ (1 + K) * Real.sqrt r := by
    rw [add_mul, one_mul]
    exact add_le_add (Real.one_le_sqrt.mpr hr₁) (hu r hr.1)
  have hp : ((T : ℝ)/r) ^ (1/8 : ℝ) ≤ Real.sqrt ((T : ℝ)/r) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le ((one_le_div hr₀).mpr (by exact_mod_cast hr.2))
      (by norm_num)
  refine (mul_le_mul_of_nonneg_left hp (add_nonneg zero_le_one (hn r))).trans ?_
  refine (mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)).trans_eq ?_
  rw [mul_assoc, ← Real.sqrt_mul hr₀.le, mul_div_cancel₀ _ hr₀.ne']

lemma local_bounded {K : ℝ} (hK : 0 ≤ K)
    (hu : ∀ r : Time, 1 ≤ r → L r ≤ K * Real.sqrt r) (T : Time) :
    BddAbove (L '' Icc 1 T) := by
  refine ⟨K * Real.sqrt T, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  exact (hu r hr.1).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (by exact_mod_cast hr.2)) hK)

lemma envelope_unique {B' h' : Time → ℝ} (he : Upright.Scale.Envelope g L B h cap)
    (he' : Upright.Scale.Envelope g L B' h' cap) (hT : 1 ≤ T) : B T = B' T ∧ h T = h' T := by
  obtain ⟨hb,hx⟩ := (he T hT).2.2
  obtain ⟨hb',hx'⟩ := (he' T hT).2.2
  have eq := hb.unique hb'
  rw [eq] at hx
  exact ⟨eq, hx.unique hx'⟩

end TetrominoDeposition.Sh.UprightScales
