/- Le Chen. The exact transform after subtracting one unit per label.
No Gaussian mixture representation of the geometric increments is required. -/
module

public import TetrominoDeposition.Goe.GeoWalk.Ratios
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Complex

namespace TetrominoDeposition.Goe.Geo.Tilt

lemma geometric_char {r : ℝ} (hr : 0 < r) (hr' : r < 1) (t : ℝ) :
    charFun (geoLaw r) t = (1 - (r : ℂ)) / (1 - r * cexp (t * I)) := by
  have h : ‖(r : ℂ) * cexp (t * I)‖ < 1 := by
    simpa [norm_mul, Real.norm_eq_abs, abs_of_pos hr] using hr'
  have hs := (hasSum_geometric_of_norm_lt_one h).mul_left (1 - (r : ℂ))
  rw [charFun_apply_real, geoLaw, integral_sum_dirac (by simp), div_eq_mul_inv, ← hs.tsum_eq]
  refine tsum_congr fun n => ?_
  rw [ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hr'.le) (pow_nonneg hr.le _)),
    real_smul, mul_pow, ← Complex.exp_natCast_mul]
  push_cast
  ring_nf

lemma geo_char_mul (d t : ℝ) :
    charFun (geoLaw (ratio d)) t * (1 - m d * (cexp (t * I) - 1)) = 1 := by
  have h := bounds d
  rw [geometric_char h.1 h.2, ← mean d]
  have hn : 1 - (ratio d : ℂ) * cexp (t * I) ≠ 0 := by
    have e : ‖(ratio d : ℂ) * cexp (t * I)‖ < 1 := by
      simpa [norm_mul, Real.norm_eq_abs, abs_of_pos h.1] using h.2
    exact sub_ne_zero.mpr (ne_of_apply_ne norm (by rw [norm_one]; exact e.ne'))
  have hr : 1 - (ratio d : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr h.2).ne'
  push_cast
  field_simp
  ring

def centered (d : ℝ) := (geoStep (ratio d) (ratio (-d))).map (fun x => x-1)

lemma char_two (d t : ℝ) :
    charFun (centered d) t = cexp (-(t * I)) *
      (charFun (geoLaw (ratio d)) t * charFun (geoLaw (ratio (-d))) (-t)) := by
  have := geoLaw_prob (bounds d).1.le (bounds d).2
  have := geoLaw_prob (bounds (-d)).1.le (bounds (-d)).2
  rw [centered, geoStep, Measure.map_map (by fun_prop) (by fun_prop),
    charFun_apply_real, integral_map (by fun_prop) (by fun_prop),
    charFun_apply_real, charFun_apply_real, ← integral_prod_mul,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [Function.comp_apply, ← Complex.exp_add]
  push_cast
  congr 1
  ring

lemma char_identity (d t : ℝ) :
    let z := cexp (t * I) - 1
    charFun (centered d) t *
      (1 - ((d:ℂ)-1)*z - m d * (1 + (m (-d):ℂ)) * z^2) = 1 := by
  intro z
  have he := Complex.exp_neg (t * I)
  have hz := Complex.exp_ne_zero (t * I)
  have h : m d - m (-d) = d := by unfold m; rw [root_neg]; ring
  have h' : (m d : ℂ) - (m (-d) : ℂ) = d := by exact_mod_cast h
  have factor :
      1 - ((d:ℂ)-1)*z - m d * (1 + (m (-d):ℂ)) * z^2 =
      (1 - m d * (cexp (t * I) - 1)) *
        (1 - m (-d) * (cexp ((-t : ℝ) * I) - 1)) * cexp (t * I) := by
    unfold z
    rw [← h', ofReal_neg, neg_mul, he]
    field_simp
    ring
  rw [factor, char_two]
  calc
    _ = (charFun (geoLaw (ratio d)) t * (1 - m d * (cexp (t * I) - 1))) *
        (charFun (geoLaw (ratio (-d))) (-t) * (1 - m (-d) * (cexp ((-t : ℝ) * I) - 1))) *
        (cexp (-(t * I)) * cexp (t * I)) := by ring
    _ = 1 := by rw [geo_char_mul, geo_char_mul, he, inv_mul_cancel₀ hz, one_mul, one_mul]

end TetrominoDeposition.Goe.Geo.Tilt
