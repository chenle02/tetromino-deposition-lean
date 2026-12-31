/-
Le Chen. Unit A3 AffineCombination: integral bounds for the error combination
and negative-part excess on the triple product, via marginal projections and
measure-preserving integral equalities. Used in assembling `Small` from
`Translates` and `EndEstimate`.
-/

module

public import TetrominoDeposition.Speed.AffineCombination.SmallUI

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open TetrominoDeposition.Graphical TetrominoDeposition.Cell TetrominoDeposition.Ages

namespace TetrominoDeposition.Speed
namespace Rays
namespace A3

lemma abs_combo_le {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a * x + b * y| ≤ a * |x| + b * |y| := by
  rw [abs_le]
  have hmx1 := mul_le_mul_of_nonneg_left (neg_abs_le x) ha
  have hmx2 := mul_le_mul_of_nonneg_left (le_abs_self x) ha
  have hmy1 := mul_le_mul_of_nonneg_left (neg_abs_le y) hb
  have hmy2 := mul_le_mul_of_nonneg_left (le_abs_self y) hb
  constructor <;> linarith only [hmx1, hmx2, hmy1, hmy2]

lemma max_arg_combo_le {w1 w2 M1 M2 M y1 y2 : ℝ}
    (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hsum : w1 + w2 = 1)
    (hM1 : M1 ≤ M) (hM2 : M2 ≤ M) :
    max (-(w1 * y1 + w2 * y2) - M) 0 ≤
      w1 * max (-y1 - M1) 0 + w2 * max (-y2 - M2) 0 := by
  have harg : -(w1 * y1 + w2 * y2) - M = w1 * (-y1 - M) + w2 * (-y2 - M) := by
    linear_combination M * hsum
  have hstep1 : max (-(w1 * y1 + w2 * y2) - M) 0 ≤
      max (w1 * (-y1 - M) + w2 * (-y2 - M)) 0 := max_mono_arg (le_of_eq harg)
  have hstep2 := max_combo_le (x := -y1 - M) (y := -y2 - M) hw1 hw2
  have hm1 : max (-y1 - M) 0 ≤ max (-y1 - M1) 0 := max_mono_arg (by linarith only [hM1])
  have hm2 : max (-y2 - M) 0 ≤ max (-y2 - M2) 0 := max_mono_arg (by linarith only [hM2])
  have hstep3 : w1 * max (-y1 - M) 0 + w2 * max (-y2 - M) 0 ≤
      w1 * max (-y1 - M1) 0 + w2 * max (-y2 - M2) 0 :=
    add_le_add (mul_le_mul_of_nonneg_left hm1 hw1) (mul_le_mul_of_nonneg_left hm2 hw2)
  exact le_trans (le_trans hstep1 hstep2) hstep3

section IntBounds

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}
  {μ₁ μ₂ : Measure (Profile ℝ)} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]

lemma err_abs_int_le {w1 w2 : ℝ} (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2)
    (fl fr : Profile ℝ × Ω → ℝ) (hfl : Integrable fl (μ₁.prod X.law))
    (hfr : Integrable fr (μ₂.prod X.law)) :
    (∫ z : (Profile ℝ × Profile ℝ) × Ω,
      |w1 * fl (z.1.1, z.2) + w2 * fr (z.1.2, z.2)| ∂((μ₁.prod μ₂).prod X.law)) ≤
      w1 * (∫ z, |fl z| ∂(μ₁.prod X.law)) + w2 * (∫ z, |fr z| ∂(μ₂.prod X.law)) := by
  have hIfl := mp_integrable (pi_l_mp (X := X) (μ₁ := μ₁) (μ₂ := μ₂)) hfl
  have hIfr := mp_integrable (pi_r_mp (X := X) (μ₁ := μ₁) (μ₂ := μ₂)) hfr
  have hIf1 : Integrable (fun z : (Profile ℝ × Profile ℝ) × Ω =>
      w1 * fl (z.1.1, z.2)) ((μ₁.prod μ₂).prod X.law) := hIfl.const_mul w1
  have hIf2 : Integrable (fun z : (Profile ℝ × Profile ℝ) × Ω =>
      w2 * fr (z.1.2, z.2)) ((μ₁.prod μ₂).prod X.law) := hIfr.const_mul w2
  have hEf_int : Integrable (fun z : (Profile ℝ × Profile ℝ) × Ω =>
      w1 * fl (z.1.1, z.2) + w2 * fr (z.1.2, z.2)) ((μ₁.prod μ₂).prod X.law) := hIf1.add hIf2
  have hEf_abs_int := hEf_int.abs
  have hR_int : Integrable (fun z : (Profile ℝ × Profile ℝ) × Ω =>
      w1 * |fl (z.1.1, z.2)| + w2 * |fr (z.1.2, z.2)|) ((μ₁.prod μ₂).prod X.law) :=
    (hIfl.abs.const_mul w1).add (hIfr.abs.const_mul w2)
  have hpoint : ∀ᵐ z : (Profile ℝ × Profile ℝ) × Ω ∂((μ₁.prod μ₂).prod X.law),
      |w1 * fl (z.1.1, z.2) + w2 * fr (z.1.2, z.2)| ≤
        w1 * |fl (z.1.1, z.2)| + w2 * |fr (z.1.2, z.2)| :=
    Filter.Eventually.of_forall (fun z => abs_combo_le hw1 hw2)
  have hm := integral_mono_ae hEf_abs_int hR_int hpoint
  have ea : (∫ z : (Profile ℝ × Profile ℝ) × Ω,
      w1 * |fl (z.1.1, z.2)| + w2 * |fr (z.1.2, z.2)| ∂((μ₁.prod μ₂).prod X.law)) =
      (∫ z : (Profile ℝ × Profile ℝ) × Ω, w1 * |fl (z.1.1, z.2)| ∂((μ₁.prod μ₂).prod X.law)) +
        ∫ z : (Profile ℝ × Profile ℝ) × Ω, w2 * |fr (z.1.2, z.2)| ∂((μ₁.prod μ₂).prod X.law) :=
    integral_add (hIfl.abs.const_mul w1) (hIfr.abs.const_mul w2)
  have em1 : (∫ z : (Profile ℝ × Profile ℝ) × Ω,
      w1 * |fl (z.1.1, z.2)| ∂((μ₁.prod μ₂).prod X.law)) =
      w1 * ∫ z : (Profile ℝ × Profile ℝ) × Ω, |fl (z.1.1, z.2)| ∂((μ₁.prod μ₂).prod X.law) :=
    integral_const_mul w1 (fun z : (Profile ℝ × Profile ℝ) × Ω => |fl (z.1.1, z.2)|)
  have em2 : (∫ z : (Profile ℝ × Profile ℝ) × Ω,
      w2 * |fr (z.1.2, z.2)| ∂((μ₁.prod μ₂).prod X.law)) =
      w2 * ∫ z : (Profile ℝ × Profile ℝ) × Ω, |fr (z.1.2, z.2)| ∂((μ₁.prod μ₂).prod X.law) :=
    integral_const_mul w2 (fun z : (Profile ℝ × Profile ℝ) × Ω => |fr (z.1.2, z.2)|)
  have mm1 : (∫ z : (Profile ℝ × Profile ℝ) × Ω, |fl (z.1.1, z.2)| ∂((μ₁.prod μ₂).prod X.law)) =
      ∫ z, |fl z| ∂(μ₁.prod X.law) :=
    mp_integral (pi_l_mp (X := X) (μ₁ := μ₁) (μ₂ := μ₂)) (fun z => |fl z|) hfl.abs.aestronglyMeasurable
  have mm2 : (∫ z : (Profile ℝ × Profile ℝ) × Ω, |fr (z.1.2, z.2)| ∂((μ₁.prod μ₂).prod X.law)) =
      ∫ z, |fr z| ∂(μ₂.prod X.law) :=
    mp_integral (pi_r_mp (X := X) (μ₁ := μ₁) (μ₂ := μ₂)) (fun z => |fr z|) hfr.abs.aestronglyMeasurable
  calc (∫ z : (Profile ℝ × Profile ℝ) × Ω,
          |w1 * fl (z.1.1, z.2) + w2 * fr (z.1.2, z.2)| ∂((μ₁.prod μ₂).prod X.law))
      ≤ (∫ z : (Profile ℝ × Profile ℝ) × Ω,
          w1 * |fl (z.1.1, z.2)| + w2 * |fr (z.1.2, z.2)| ∂((μ₁.prod μ₂).prod X.law)) := hm
    _ = (∫ z : (Profile ℝ × Profile ℝ) × Ω,
          w1 * |fl (z.1.1, z.2)| ∂((μ₁.prod μ₂).prod X.law)) +
        (∫ z : (Profile ℝ × Profile ℝ) × Ω,
          w2 * |fr (z.1.2, z.2)| ∂((μ₁.prod μ₂).prod X.law)) := ea
    _ = w1 * (∫ z : (Profile ℝ × Profile ℝ) × Ω, |fl (z.1.1, z.2)| ∂((μ₁.prod μ₂).prod X.law)) +
        w2 * (∫ z : (Profile ℝ × Profile ℝ) × Ω, |fr (z.1.2, z.2)| ∂((μ₁.prod μ₂).prod X.law)) := by
      rw [em1, em2]
    _ = w1 * (∫ z, |fl z| ∂(μ₁.prod X.law)) + w2 * (∫ z, |fr z| ∂(μ₂.prod X.law)) := by
      rw [mm1, mm2]

lemma u_excess_int_le {w1 w2 M M1 M2 : ℝ} (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hsum : w1 + w2 = 1)
    (hM1 : M1 ≤ M) (hM2 : M2 ≤ M)
    (Yl Yr : Profile ℝ × Ω → ℝ) (hYl : Integrable Yl (μ₁.prod X.law))
    (hYr : Integrable Yr (μ₂.prod X.law)) :
    (∫ z : (Profile ℝ × Profile ℝ) × Ω,
      max (-(w1 * Yl (z.1.1, z.2) + w2 * Yr (z.1.2, z.2)) - M) 0 ∂((μ₁.prod μ₂).prod X.law)) ≤
      w1 * (∫ z, max (-Yl z - M1) 0 ∂(μ₁.prod X.law)) +
        w2 * (∫ z, max (-Yr z - M2) 0 ∂(μ₂.prod X.law)) := by
  have hYl1 := mp_integrable (pi_l_mp (X := X) (μ₁ := μ₁) (μ₂ := μ₂)) hYl
  have hYr2 := mp_integrable (pi_r_mp (X := X) (μ₁ := μ₁) (μ₂ := μ₂)) hYr
  have hU1_l : Integrable (fun z' : Profile ℝ × Ω => -Yl z' - M1) (μ₁.prod X.law) :=
    hYl.neg.sub (integrable_const M1)
  have hU2_l : Integrable (fun z' : Profile ℝ × Ω => -Yr z' - M2) (μ₂.prod X.law) :=
    hYr.neg.sub (integrable_const M2)
  have hUI1_l := int_max_of hU1_l
  have hUI2_l := int_max_of hU2_l
  have hU1_tri : Integrable (fun z : (Profile ℝ × Profile ℝ) × Ω =>
      max (-Yl (z.1.1, z.2) - M1) 0) ((μ₁.prod μ₂).prod X.law) :=
    mp_integrable (pi_l_mp (X := X) (μ₁ := μ₁) (μ₂ := μ₂)) hUI1_l
  have hU2_tri : Integrable (fun z : (Profile ℝ × Profile ℝ) × Ω =>
      max (-Yr (z.1.2, z.2) - M2) 0) ((μ₁.prod μ₂).prod X.law) :=
    mp_integrable (pi_r_mp (X := X) (μ₁ := μ₁) (μ₂ := μ₂)) hUI2_l
  have hL_int : Integrable (fun z : (Profile ℝ × Profile ℝ) × Ω =>
      w1 * max (-Yl (z.1.1, z.2) - M1) 0 + w2 * max (-Yr (z.1.2, z.2) - M2) 0)
      ((μ₁.prod μ₂).prod X.law) := (hU1_tri.const_mul w1).add (hU2_tri.const_mul w2)
  have hF_g : Integrable (fun z : (Profile ℝ × Profile ℝ) × Ω =>
      -(w1 * Yl (z.1.1, z.2) + w2 * Yr (z.1.2, z.2)) - M) ((μ₁.prod μ₂).prod X.law) := by
    have h1 : Integrable (fun z : (Profile ℝ × Profile ℝ) × Ω =>
        w1 * Yl (z.1.1, z.2)) ((μ₁.prod μ₂).prod X.law) := hYl1.const_mul w1
    have h2 : Integrable (fun z : (Profile ℝ × Profile ℝ) × Ω =>
        w2 * Yr (z.1.2, z.2)) ((μ₁.prod μ₂).prod X.law) := hYr2.const_mul w2
    have hs : Integrable (fun z : (Profile ℝ × Profile ℝ) × Ω =>
        w1 * Yl (z.1.1, z.2) + w2 * Yr (z.1.2, z.2)) ((μ₁.prod μ₂).prod X.law) := h1.add h2
    exact hs.neg.sub (integrable_const M)
  have hF_int := int_max_of hF_g
  have hpoint : ∀ᵐ z : (Profile ℝ × Profile ℝ) × Ω ∂((μ₁.prod μ₂).prod X.law),
      max (-(w1 * Yl (z.1.1, z.2) + w2 * Yr (z.1.2, z.2)) - M) 0 ≤
        w1 * max (-Yl (z.1.1, z.2) - M1) 0 + w2 * max (-Yr (z.1.2, z.2) - M2) 0 :=
    Filter.Eventually.of_forall (fun z => max_arg_combo_le hw1 hw2 hsum hM1 hM2)
  have hm := integral_mono_ae hF_int hL_int hpoint
  have ea : (∫ z : (Profile ℝ × Profile ℝ) × Ω,
      w1 * max (-Yl (z.1.1, z.2) - M1) 0 + w2 * max (-Yr (z.1.2, z.2) - M2) 0
      ∂((μ₁.prod μ₂).prod X.law)) =
      (∫ z : (Profile ℝ × Profile ℝ) × Ω, w1 * max (-Yl (z.1.1, z.2) - M1) 0
        ∂((μ₁.prod μ₂).prod X.law)) +
        ∫ z : (Profile ℝ × Profile ℝ) × Ω, w2 * max (-Yr (z.1.2, z.2) - M2) 0
          ∂((μ₁.prod μ₂).prod X.law) :=
    integral_add (hU1_tri.const_mul w1) (hU2_tri.const_mul w2)
  have em1 : (∫ z : (Profile ℝ × Profile ℝ) × Ω,
      w1 * max (-Yl (z.1.1, z.2) - M1) 0 ∂((μ₁.prod μ₂).prod X.law)) =
      w1 * ∫ z : (Profile ℝ × Profile ℝ) × Ω, max (-Yl (z.1.1, z.2) - M1) 0
        ∂((μ₁.prod μ₂).prod X.law) :=
    integral_const_mul w1 (fun z : (Profile ℝ × Profile ℝ) × Ω => max (-Yl (z.1.1, z.2) - M1) 0)
  have em2 : (∫ z : (Profile ℝ × Profile ℝ) × Ω,
      w2 * max (-Yr (z.1.2, z.2) - M2) 0 ∂((μ₁.prod μ₂).prod X.law)) =
      w2 * ∫ z : (Profile ℝ × Profile ℝ) × Ω, max (-Yr (z.1.2, z.2) - M2) 0
        ∂((μ₁.prod μ₂).prod X.law) :=
    integral_const_mul w2 (fun z : (Profile ℝ × Profile ℝ) × Ω => max (-Yr (z.1.2, z.2) - M2) 0)
  have mm1 : (∫ z : (Profile ℝ × Profile ℝ) × Ω, max (-Yl (z.1.1, z.2) - M1) 0
      ∂((μ₁.prod μ₂).prod X.law)) = ∫ z, max (-Yl z - M1) 0 ∂(μ₁.prod X.law) :=
    mp_integral (pi_l_mp (X := X) (μ₁ := μ₁) (μ₂ := μ₂))
      (fun z => max (-Yl z - M1) 0) hUI1_l.aestronglyMeasurable
  have mm2 : (∫ z : (Profile ℝ × Profile ℝ) × Ω, max (-Yr (z.1.2, z.2) - M2) 0
      ∂((μ₁.prod μ₂).prod X.law)) = ∫ z, max (-Yr z - M2) 0 ∂(μ₂.prod X.law) :=
    mp_integral (pi_r_mp (X := X) (μ₁ := μ₁) (μ₂ := μ₂))
      (fun z => max (-Yr z - M2) 0) hUI2_l.aestronglyMeasurable
  calc (∫ z : (Profile ℝ × Profile ℝ) × Ω,
          max (-(w1 * Yl (z.1.1, z.2) + w2 * Yr (z.1.2, z.2)) - M) 0 ∂((μ₁.prod μ₂).prod X.law))
      ≤ (∫ z : (Profile ℝ × Profile ℝ) × Ω,
          w1 * max (-Yl (z.1.1, z.2) - M1) 0 + w2 * max (-Yr (z.1.2, z.2) - M2) 0
          ∂((μ₁.prod μ₂).prod X.law)) := hm
    _ = (∫ z : (Profile ℝ × Profile ℝ) × Ω,
          w1 * max (-Yl (z.1.1, z.2) - M1) 0 ∂((μ₁.prod μ₂).prod X.law)) +
        (∫ z : (Profile ℝ × Profile ℝ) × Ω,
          w2 * max (-Yr (z.1.2, z.2) - M2) 0 ∂((μ₁.prod μ₂).prod X.law)) := ea
    _ = w1 * (∫ z : (Profile ℝ × Profile ℝ) × Ω, max (-Yl (z.1.1, z.2) - M1) 0
          ∂((μ₁.prod μ₂).prod X.law)) +
        w2 * (∫ z : (Profile ℝ × Profile ℝ) × Ω, max (-Yr (z.1.2, z.2) - M2) 0
          ∂((μ₁.prod μ₂).prod X.law)) := by
      rw [em1, em2]
    _ = w1 * (∫ z, max (-Yl z - M1) 0 ∂(μ₁.prod X.law)) +
        w2 * (∫ z, max (-Yr z - M2) 0 ∂(μ₂.prod X.law)) := by
      rw [mm1, mm2]

end IntBounds

end A3
end Rays
end TetrominoDeposition.Speed
