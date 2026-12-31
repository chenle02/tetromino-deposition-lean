/- Use the even part of the two densities. A Gaussian
exponential envelope controls the remainder on the whole line. -/
module

public import TetrominoDeposition.Goe.CandidateMeanTiltTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1400000

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Goe.FlatTransfer

theorem evenTiltEstimate : EvenTiltEstimate := by
  intro D p A hD hA
  have hd : 0 < (D : ℝ) := by exact_mod_cast hD
  let a := p / (D : ℝ)
  let b := p ^ 2 / (D : ℝ)
  have hb : 0 ≤ b := by unfold b; positivity
  let K := Real.exp (8 * b) * (2 * Real.exp (D * (8 * a) ^ 2))
  refine ⟨A + K, 1, by unfold K; positivity, one_pos, ?_⟩
  intro t ht ht1 Ω _ P _ U Z hu hu0 hu2 hz
  let s := t ^ (1/4 : ℝ)
  let v := t ^ (1/3 : ℝ)
  have hs : 0 < s := by unfold s; positivity
  have hv : 0 < v := by unfold v; positivity
  have hs1 : s ≤ 1 := Real.rpow_le_one ht.le ht1 (by norm_num)
  have hsq : s ^ 2 = Real.sqrt t := by
    unfold s
    rw [← Real.rpow_mul_natCast ht.le, Real.sqrt_eq_rpow]
    norm_num
  have hvq : t ^ (2/3 : ℝ) = v ^ 2 := by
    unfold v
    rw [← Real.rpow_mul_natCast ht.le]
    norm_num
  have hrate : t ^ (13/12 : ℝ) = s ^ 3 * v := by
    unfold s v
    rw [← Real.rpow_mul_natCast ht.le, ← Real.rpow_add ht]
    norm_num
  let W (q : ℝ) (w : Ω) := U w * Real.exp (q / D * Z w - Real.sqrt t * q ^ 2 / D)
  have hi (c : ℝ) : Integrable (fun w => Real.exp (c * Z w)) P :=
    hz.integrable_comp (integrable_exp_mul_gaussianReal c)
  have hW (q : ℝ) : Integrable (W q) P := by
    have hL : MemLp (fun w => Real.exp (q / D * Z w - Real.sqrt t * q ^ 2 / D)) 2 P := by
      refine (memLp_two_iff_integrable_sq (AEMeasurable.aestronglyMeasurable ?_)).2 ?_
      · exact ((aemeasurable_const.mul hz.aemeasurable).sub aemeasurable_const).exp
      · refine ((hi (2 * (q / D))).mul_const
          (Real.exp (-(2 * (Real.sqrt t * q ^ 2 / D))))).congr ?_
        filter_upwards with w
        simp only [sq, ← Real.exp_add]
        congr 1
        ring
    exact hu.integrable_mul hL
  refine ⟨hW p, hW (-p), ?_⟩
  -- The increment is standardized only by the common scale s. Both
  -- signs of its exponential have the same moment, independent of t.
  let Y (w : Ω) := |a * Z w / s| + b
  let E (w : Ω) := Real.exp (4 * Y w)
  let c := 8 * a / s
  let H (w : Ω) := Real.exp (8*b) * (Real.exp (c * Z w) + Real.exp (-c * Z w))
  have hH : Integrable H P := ((hi c).add (hi (-c))).const_mul _
  have hK : (∫ w, H w ∂P) = K := by
    have mg (u : ℝ) : (∫ w, Real.exp (u * Z w) ∂P) = Real.exp ((D : ℝ) * s ^ 2 * u ^ 2) := by
      change mgf Z P u = _
      rw [mgf_gaussianReal hz, NNReal.coe_mul,
        Real.coe_toNNReal _ (by positivity : 0 ≤ 2 * Real.sqrt t), hsq]
      congr 1
      ring
    unfold H K
    rw [integral_const_mul, integral_add (hi c) (hi (-c)), mg, mg, neg_sq, ← two_mul,
      show (D : ℝ) * s ^ 2 * c ^ 2 = D * (8 * a) ^ 2 by unfold c; field_simp]
  have henv (w : Ω) : E w ^ 2 ≤ H w := by
    unfold E Y H
    rw [sq, ← Real.exp_add]
    rcases le_total 0 (a * Z w / s) with hx | hx
    · rw [abs_of_nonneg hx]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (Real.exp_pos _).le) (Real.exp_pos _).le)
      rw [← Real.exp_add]
      unfold c
      congr 1
      ring
    · rw [abs_of_nonpos hx]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (Real.exp_pos _).le) (Real.exp_pos _).le)
      rw [← Real.exp_add]
      unfold c
      congr 1
      ring
  have tay (x : ℝ) :
      |Real.exp x - (1 + x + x ^ 2 / 2)| ≤ |x| ^ 3 * Real.exp |x| := by
    have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (x : ℂ) 3
    norm_num [Finset.sum_range_succ, Nat.factorial, ← Complex.ofReal_exp,
      ← Complex.ofReal_pow, ← Complex.ofReal_div, ← Complex.ofReal_add,
      ← Complex.ofReal_sub, Complex.norm_real] at h
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    push_cast
    simpa only [Complex.ofReal_pow, Complex.ofReal_exp] using h
  -- Bound the even remainder by 2s³ E. The shifts in the second
  -- Taylor terms also leave the deterministic quantity b²s⁴/2.
  let d := p ^ 2 / (2 * (D : ℝ) ^ 2)
  let g := 1 - s ^ 2 * b
  have even (w : Ω) :
      |(Real.exp (a * Z w - s ^ 2 * b) + Real.exp (-(a * Z w) - s ^ 2 * b)) / 2 -
        (g + d * Z w ^ 2)| ≤ 2 * s ^ 3 * E w := by
    have hy : 0 ≤ Y w := add_nonneg (abs_nonneg _) hb
    have hy' : Y w ≤ Real.exp (Y w) := by linarith [Real.add_one_le_exp (Y w)]
    have small (x : ℝ) (hx : |x| = |a * Z w|) :
        |Real.exp (x - s ^ 2 * b) - (1 + (x - s ^ 2 * b) + (x - s ^ 2 * b) ^ 2 / 2)| ≤
          s ^ 3 * E w := by
      have hh : |x - s ^ 2 * b| ≤ s * Y w := by
        refine (abs_sub _ _).trans ?_
        rw [hx, abs_of_nonneg (by positivity : 0 ≤ s ^ 2 * b)]
        unfold Y
        rw [abs_div, abs_of_pos hs, mul_add, mul_div_cancel₀ _ hs.ne']
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (pow_le_of_le_one hs.le hs1 (by decide)) hb)
      refine (tay _).trans ?_
      calc
        _ ≤ (s * Real.exp (Y w)) ^ 3 * Real.exp (Y w) := by
          exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _)
            (hh.trans (mul_le_mul_of_nonneg_left hy' hs.le)) _)
            (Real.exp_le_exp.mpr (hh.trans (mul_le_of_le_one_left hy hs1)))
            (Real.exp_pos _).le (by positivity)
        _ = s ^ 3 * E w := by
          unfold E
          rw [mul_pow, mul_assoc, ← pow_succ, ← Real.exp_natCast_mul]
          norm_num
    have h1 := abs_le.mp (small (a * Z w) rfl)
    have h2 := abs_le.mp (small (-(a * Z w)) (abs_neg _))
    have h3 : (s ^ 2 * b) ^ 2 ≤ s ^ 3 * E w := by
      rw [mul_pow, ← pow_mul]
      have h4 : s ^ (2*2) ≤ s ^ 3 := pow_le_pow_of_le_one hs.le hs1 (by decide)
      have h5 : b ≤ Real.exp (Y w) := (le_add_of_nonneg_left (abs_nonneg _)).trans hy'
      refine mul_le_mul h4 ((pow_le_pow_left₀ hb h5 2).trans ?_) (sq_nonneg _) (by positivity)
      rw [sq, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hd' : d = a ^ 2 / 2 := by unfold d a; ring
    rw [hd']
    unfold g
    rw [abs_le]
    constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3, sq_nonneg (s ^ 2 * b)]
  have hz2 : MemLp (fun w => Z w ^ 2) 2 P := by
    have h4 : MemLp Z (↑(4 : ℕ)) P := hz.memLp_comp (memLp_id_gaussianReal' _ (by simp))
    refine (memLp_two_iff_integrable_sq (hz.aemeasurable.pow_const 2).aestronglyMeasurable).mpr ?_
    simpa only [Real.norm_eq_abs, ← pow_mul, show 2*2 = 4 by decide, Even.pow_abs (by decide : Even 4)]
      using h4.integrable_norm_pow (by decide)
  let R (w : Ω) := (W p w + W (-p) w) / 2 - (g * U w + d * (U w * Z w ^ 2))
  have hiR : Integrable R P :=
    (((hW p).add (hW (-p))).div_const 2).sub
      (((hu.integrable one_le_two).const_mul g).add ((hu.integrable_mul hz2).const_mul d))
  have hR : (∫ w, R w ∂P) = ((∫ w, W p w ∂P) + (∫ w, W (-p) w ∂P)) / 2 -
      d * covariance U (fun w => Z w ^ 2) P := by
    have hw : Integrable (fun w => (W p w + W (-p) w) / 2) P :=
      ((hW p).add (hW (-p))).div_const _
    have h1 : Integrable (fun w => g * U w) P := (hu.integrable one_le_two).const_mul _
    have h2 : Integrable (fun w => d * (U w * Z w ^ 2)) P := (hu.integrable_mul hz2).const_mul _
    have h12 : Integrable (fun w => g * U w + d * (U w * Z w ^ 2)) P := h1.add h2
    unfold R
    rw [integral_sub hw h12, integral_div, integral_add (hW p) (hW (-p)),
      integral_add h1 h2, integral_const_mul, integral_const_mul, covariance_eq_sub hu hz2, hu0]
    simp
  -- Weighted Young inequality with height scale v = t^(1/3).
  have hpoint (w : Ω) : |R w| ≤ s ^ 3 * (U w ^ 2 / v + v * H w) := by
    have heq : R w = U w *
        ((Real.exp (a * Z w - s ^ 2 * b) + Real.exp (-(a * Z w) - s ^ 2 * b)) / 2 -
          (g + d * Z w ^ 2)) := by
      unfold R W a b
      rw [hsq, neg_div, neg_mul, neg_sq, mul_div_assoc (Real.sqrt t)]
      ring
    rw [heq, abs_mul]
    refine le_trans (mul_le_mul_of_nonneg_left (even w) (abs_nonneg _)) ?_
    have hy : 2 * |U w| * E w ≤ U w ^ 2 / v + v * H w := by
      rw [← sub_le_iff_le_add, le_div_iff₀ hv]
      nlinarith only [sq_nonneg (|U w| - v * E w), sq_abs (U w),
        mul_le_mul_of_nonneg_left (henv w) (sq_nonneg v)]
    convert mul_le_mul_of_nonneg_left hy (pow_pos hs 3).le using 1
    ring
  change |((∫ w, W p w ∂P) + (∫ w, W (-p) w ∂P)) / 2 -
      d * covariance U (fun w => Z w ^ 2) P| ≤ _
  rw [← hR, hrate]
  have h1 : Integrable (fun w => U w ^ 2 / v) P := hu.integrable_sq.div_const _
  have h2 : Integrable (fun w => v * H w) P := hH.const_mul _
  have hdom : Integrable (fun w => s ^ 3 * (U w ^ 2 / v + v * H w)) P :=
    (h1.add h2).const_mul _
  refine abs_integral_le_integral_abs.trans ((integral_mono hiR.abs hdom hpoint).trans ?_)
  rw [integral_const_mul, integral_add h1 h2, integral_div, integral_const_mul, hK]
  rw [hvq] at hu2
  calc
    _ ≤ s ^ 3 * (A * v ^ 2 / v + v * K) :=
      mul_le_mul_of_nonneg_left (add_le_add_left (div_le_div_of_nonneg_right hu2 hv.le) _)
        (pow_pos hs 3).le
    _ = _ := by field_simp

end TetrominoDeposition.Goe.FlatTransfer
