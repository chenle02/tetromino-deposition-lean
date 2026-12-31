/-
Le Chen. The edge chord, module 11 (half plane), part 1: the function of the two martingales
(Book, Chapter 14).

For x ≥ 0 put Φ(x, y) = Re[(x + iy) log(x + iy)], principal branch (argument in [−π/2, π/2]),
Φ(0, 0) = 0 (`Complex.log 0 = 0`). With F(w) = w log w, F' = log w + 1 and F'' = 1/w, so
Φ_xx = x/|z|², Φ_yy = −x/|z|², Φ_xy = y/|z|² (`phi_expand`). The error of the quadratic Taylor
formula, R(z, h) = F(z + h) − F(z) − F'(z) h − h²/(2z), satisfies |R| ≤ C_T |h|³/|z|² with
C_T = 100 whenever Re z > 0 and Re(z + h) ≥ 0 (`taylor_cubic`), as in the book: rescale to the
unit semicircle, removing the linear term from the change of scale (`Rz_smul`); within distance
1/2 use the third order of log(1 + u) (`near_bound`, constant 3/2, from Mathlib's
`Complex.norm_log_sub_logTaylor_le`), farther away the quadratic growth of F (`far_unit`).
Also Φ ≥ x log x − (π/2)|y| (`phi_lower`), |Φ| ≤ 4(1 + x² + y²) (`phi_growth`) and
measurability (`phi_meas`).
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

@[expose] public section
noncomputable section

open Complex

namespace TetrominoDeposition.Cell.Edge

/-! ### The function and its Taylor error -/

/-- F(w) = w log w, principal branch. -/
def Fz (w : ℂ) : ℂ := w * Complex.log w

/-- The point x + iy. -/
def cz (x y : ℝ) : ℂ := ⟨x, y⟩

/-- Φ(x, y) = Re[(x + iy) log(x + iy)]. -/
def Phi (x y : ℝ) : ℝ := (Fz (cz x y)).re

/-- The error of the quadratic Taylor formula for F at z with increment h. -/
def Rz (z h : ℂ) : ℂ := Fz (z + h) - Fz z - (Complex.log z + 1) * h - h ^ 2 / (2 * z)

lemma Fz_smul {s : ℝ} (hs : 0 < s) (w : ℂ) :
    Fz ((s : ℂ) * w) = s * Fz w + s * Real.log s * w := by
  by_cases hw : w = 0
  · subst hw; simp [Fz]
  · unfold Fz
    rw [log_ofReal_mul hs hw]
    ring

/-- The change of scale: the linear term s log s · w cancels in the Taylor error. -/
lemma Rz_smul {s : ℝ} (hs : 0 < s) {ζ : ℂ} (hζ : ζ ≠ 0) (η : ℂ) :
    Rz ((s : ℂ) * ζ) ((s : ℂ) * η) = s * Rz ζ η := by
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  unfold Rz
  rw [← mul_add, Fz_smul hs, Fz_smul hs, log_ofReal_mul hs hζ]
  field_simp
  ring

lemma norm_log_le (w : ℂ) : ‖Complex.log w‖ ≤ |Real.log ‖w‖| + Real.pi := by
  calc ‖Complex.log w‖ ≤ |(Complex.log w).re| + |(Complex.log w).im| :=
        norm_le_abs_re_add_abs_im _
    _ ≤ _ := by rw [log_re, log_im]; exact add_le_add le_rfl (abs_arg_le_pi w)

lemma norm_log_le_half {w : ℂ} (hw : 0 ≤ w.re) :
    ‖Complex.log w‖ ≤ |Real.log ‖w‖| + Real.pi / 2 := by
  calc ‖Complex.log w‖ ≤ |(Complex.log w).re| + |(Complex.log w).im| :=
        norm_le_abs_re_add_abs_im _
    _ ≤ _ := by
        rw [log_re, log_im]; exact add_le_add le_rfl (abs_arg_le_pi_div_two_iff.2 hw)

lemma tlog_le {t : ℝ} (ht : 0 ≤ t) : t * |Real.log t| ≤ 1 + t ^ 2 := by
  rcases ht.eq_or_lt with h | h
  · subst h; simp
  · by_cases h1 : t ≤ 1
    · have h2 := Real.abs_log_mul_self_lt t h h1
      rw [abs_mul, abs_of_pos h] at h2
      nlinarith [sq_nonneg t]
    · rw [not_le] at h1
      have h3 : 0 ≤ Real.log t := Real.log_nonneg h1.le
      have h4 := Real.log_le_sub_one_of_pos h
      rw [abs_of_nonneg h3]
      nlinarith

lemma Fz_norm_le (w : ℂ) : ‖Fz w‖ ≤ 1 + ‖w‖ ^ 2 + Real.pi * ‖w‖ := by
  unfold Fz
  rw [norm_mul]
  have h := tlog_le (norm_nonneg w)
  calc ‖w‖ * ‖Complex.log w‖ ≤ ‖w‖ * (|Real.log ‖w‖| + Real.pi) :=
        mul_le_mul_of_nonneg_left (norm_log_le w) (norm_nonneg _)
    _ ≤ _ := by nlinarith

lemma Fz_norm_le_half {w : ℂ} (hw : 0 ≤ w.re) :
    ‖Fz w‖ ≤ 1 + ‖w‖ ^ 2 + Real.pi / 2 * ‖w‖ := by
  unfold Fz
  rw [norm_mul]
  have h := tlog_le (norm_nonneg w)
  calc ‖w‖ * ‖Complex.log w‖ ≤ ‖w‖ * (|Real.log ‖w‖| + Real.pi / 2) :=
        mul_le_mul_of_nonneg_left (norm_log_le_half hw) (norm_nonneg _)
    _ ≤ _ := by nlinarith

/-! ### The near case: third order of log(1 + u) -/

lemma logTaylor_three (u : ℂ) : logTaylor (2 + 1) u = u - u ^ 2 / 2 := by
  simp [logTaylor, Finset.sum_range_succ]
  ring

/-- Within distance |z|/2 the error is at most (3/2)|h|³/|z|². -/
theorem near_bound {z h : ℂ} (hz : 0 < z.re) (hh : ‖h‖ ≤ ‖z‖ / 2) :
    ‖Rz z h‖ ≤ 3 / 2 * ‖h‖ ^ 3 / ‖z‖ ^ 2 := by
  have hz0 : z ≠ 0 := fun h0 => by simp [h0] at hz
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  set u := h / z with hu
  have hhu : h = z * u := by rw [hu]; field_simp
  have hnu : ‖u‖ = ‖h‖ / ‖z‖ := by rw [hu, norm_div]
  have hun : ‖u‖ ≤ 1 / 2 := by
    rw [hnu, div_le_iff₀ hzn]; linarith
  have h1u : 0 < (1 + u).re := by
    have h5 := abs_re_le_norm u
    have h6 := neg_abs_le u.re
    simp only [add_re, one_re]
    linarith
  have h1u0 : (1 + u) ≠ 0 := fun h0 => by rw [h0] at h1u; simp at h1u
  have hlog : Complex.log (z * (1 + u)) = Complex.log z + Complex.log (1 + u) := by
    rw [log_mul_eq_add_log_iff hz0 h1u0]
    have a1 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hz)
    have a2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl h1u)
    rw [abs_lt] at a1 a2
    constructor <;> linarith [Real.pi_pos]
  have hE := norm_log_sub_logTaylor_le 2 (z := u) (by linarith)
  rw [logTaylor_three] at hE
  set E := Complex.log (1 + u) - (u - u ^ 2 / 2) with hEdef
  have hinv : (1 - ‖u‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hE' : ‖E‖ ≤ 2 / 3 * ‖u‖ ^ 3 := by
    have h7 : ‖E‖ ≤ ‖u‖ ^ 3 * (1 - ‖u‖)⁻¹ / 3 := by
      have h8 := hE
      norm_num at h8
      exact h8
    calc ‖E‖ ≤ ‖u‖ ^ 3 * (1 - ‖u‖)⁻¹ / 3 := h7
      _ ≤ ‖u‖ ^ 3 * 2 / 3 := by gcongr
      _ = _ := by ring
  have key : Rz z h = z * ((1 + u) * E - u ^ 3 / 2) := by
    unfold Rz Fz
    have e1 : z + z * u = z * (1 + u) := by ring
    rw [hhu, e1, hlog, hEdef]
    field_simp
    ring
  have h1 : ‖(1 + u) * E - u ^ 3 / 2‖ ≤ 3 / 2 * ‖u‖ ^ 3 := by
    have h9 : ‖1 + u‖ ≤ 3 / 2 := by
      calc ‖1 + u‖ ≤ ‖(1 : ℂ)‖ + ‖u‖ := norm_add_le _ _
        _ ≤ 3 / 2 := by rw [norm_one]; linarith
    have h10 : ‖u ^ 3 / 2‖ = ‖u‖ ^ 3 / 2 := by
      rw [norm_div, norm_pow]; norm_num
    calc ‖(1 + u) * E - u ^ 3 / 2‖ ≤ ‖(1 + u) * E‖ + ‖u ^ 3 / 2‖ := norm_sub_le _ _
      _ = ‖1 + u‖ * ‖E‖ + ‖u‖ ^ 3 / 2 := by rw [norm_mul, h10]
      _ ≤ 3 / 2 * (2 / 3 * ‖u‖ ^ 3) + ‖u‖ ^ 3 / 2 := by
          gcongr
      _ = _ := by ring
  rw [key, norm_mul]
  calc ‖z‖ * ‖(1 + u) * E - u ^ 3 / 2‖ ≤ ‖z‖ * (3 / 2 * ‖u‖ ^ 3) :=
        mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = _ := by rw [hnu]; field_simp

/-! ### The far case on the unit semicircle: quadratic growth -/

/-- On the unit circle, for an increment of length at least 1/2 staying in the half plane, the
error is at most 100 |η|³. -/
theorem far_unit {ζ η : ℂ} (hζ1 : ‖ζ‖ = 1) (hζ : 0 ≤ ζ.re) (hw : 0 ≤ (ζ + η).re)
    (hη : 1 / 2 ≤ ‖η‖) : ‖Rz ζ η‖ ≤ 100 * ‖η‖ ^ 3 := by
  set a := ‖η‖ with ha
  set t := ‖ζ + η‖ with htdef
  have ht0 : 0 ≤ t := norm_nonneg _
  have ht : t ≤ 1 + a := by
    rw [htdef, ha, ← hζ1]; exact norm_add_le _ _
  have hF1 := Fz_norm_le_half hw
  rw [← htdef] at hF1
  have hlog : ‖Complex.log ζ‖ ≤ Real.pi / 2 := by
    have h := norm_log_le_half hζ
    rw [hζ1, Real.log_one, abs_zero, zero_add] at h
    exact h
  have hF2 : ‖Fz ζ‖ ≤ Real.pi / 2 := by
    unfold Fz; rw [norm_mul, hζ1, one_mul]; exact hlog
  have hL : ‖(Complex.log ζ + 1) * η‖ ≤ (Real.pi / 2 + 1) * a := by
    rw [norm_mul]
    have h : ‖Complex.log ζ + 1‖ ≤ Real.pi / 2 + 1 := by
      calc ‖Complex.log ζ + 1‖ ≤ ‖Complex.log ζ‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ ≤ _ := by rw [norm_one]; linarith
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  have hQ : ‖η ^ 2 / (2 * ζ)‖ = a ^ 2 / 2 := by
    rw [norm_div, norm_pow, norm_mul, hζ1, ← ha]; norm_num
  have hsum : ‖Rz ζ η‖ ≤ (1 + t ^ 2 + Real.pi / 2 * t) + Real.pi / 2 +
      (Real.pi / 2 + 1) * a + a ^ 2 / 2 := by
    unfold Rz
    have s1 := norm_sub_le (Fz (ζ + η) - Fz ζ - (Complex.log ζ + 1) * η) (η ^ 2 / (2 * ζ))
    have s2 := norm_sub_le (Fz (ζ + η) - Fz ζ) ((Complex.log ζ + 1) * η)
    have s3 := norm_sub_le (Fz (ζ + η)) (Fz ζ)
    rw [hQ] at s1
    linarith
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have ht2 : t ^ 2 ≤ (1 + a) ^ 2 := by gcongr
  have hpt : Real.pi / 2 * t ≤ 3.15 / 2 * (1 + a) := by nlinarith
  have hpa : Real.pi / 2 * a ≤ 3.15 / 2 * a := by nlinarith
  have ha2 : a / 2 ≤ a ^ 2 := by nlinarith
  have ha3 : a ^ 2 / 2 ≤ a ^ 3 := by nlinarith
  nlinarith

/-! ### The cubic bound -/

/-- The cubic Taylor error on the half plane, with C_T = 100. -/
theorem taylor_cubic {z h : ℂ} (hz : 0 < z.re) (hzh : 0 ≤ (z + h).re) :
    ‖Rz z h‖ ≤ 100 * ‖h‖ ^ 3 / ‖z‖ ^ 2 := by
  have hz0 : z ≠ 0 := fun h0 => by simp [h0] at hz
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  by_cases hh : ‖h‖ ≤ ‖z‖ / 2
  · calc ‖Rz z h‖ ≤ 3 / 2 * ‖h‖ ^ 3 / ‖z‖ ^ 2 := near_bound hz hh
      _ ≤ _ := by gcongr; norm_num
  · rw [not_le] at hh
    set s := ‖z‖ with hsdef
    have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hzn.ne'
    set ζ := z / (s : ℂ) with hζdef
    set η := h / (s : ℂ) with hηdef
    have hnorm : ‖(s : ℂ)‖ = s := by rw [norm_real, Real.norm_of_nonneg hzn.le]
    have ez : z = (s : ℂ) * ζ := by rw [hζdef]; field_simp
    have eh : h = (s : ℂ) * η := by rw [hηdef]; field_simp
    have hζ1 : ‖ζ‖ = 1 := by rw [hζdef, norm_div, hnorm, hsdef, div_self hzn.ne']
    have hηn : ‖η‖ = ‖h‖ / s := by rw [hηdef, norm_div, hnorm]
    have hζre : 0 ≤ ζ.re := by rw [hζdef, div_ofReal_re]; positivity
    have hwre : 0 ≤ (ζ + η).re := by
      rw [hζdef, hηdef, ← add_div, div_ofReal_re]; positivity
    have hη : 1 / 2 ≤ ‖η‖ := by
      rw [hηn, le_div_iff₀ hzn]; linarith
    have hζ0 : ζ ≠ 0 := fun h0 => by rw [h0, norm_zero] at hζ1; norm_num at hζ1
    have hfar := far_unit hζ1 hζre hwre hη
    have e : Rz z h = s * Rz ζ η := by
      rw [ez, eh, Rz_smul hzn hζ0]
    rw [e, norm_mul, hnorm]
    calc s * ‖Rz ζ η‖ ≤ s * (100 * ‖η‖ ^ 3) := mul_le_mul_of_nonneg_left hfar hzn.le
      _ = _ := by rw [hηn]; field_simp

/-! ### The real form -/

lemma cz_add (x y dx dy : ℝ) : cz (x + dx) (y + dy) = cz x y + cz dx dy :=
  Complex.ext (by simp [cz]) (by simp [cz])

lemma cz_sq_norm (x y : ℝ) : ‖cz x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [Complex.sq_norm, normSq_apply]
  show x * x + y * y = _
  ring

lemma cz_ne_zero {x y : ℝ} (hx : 0 < x) : cz x y ≠ 0 := fun h => by
  have h1 : (cz x y).re = 0 := by rw [h]; rfl
  simp only [cz] at h1
  linarith

/-- Φ = x log|z| − y arg z. -/
lemma phi_eq (x y : ℝ) : Phi x y = x * Real.log ‖cz x y‖ - y * arg (cz x y) := by
  unfold Phi Fz
  rw [mul_re, log_re, log_im]
  rfl

/-- The quadratic Taylor formula for Φ: the gradient is (log|z| + 1, −arg z), the Hessian
(x, y; y, −x)/|z|², and the error is the real part of R. -/
theorem phi_expand {x y : ℝ} (hx : 0 < x) (dx dy : ℝ) :
    Phi (x + dx) (y + dy) - Phi x y - ((Real.log ‖cz x y‖ + 1) * dx - arg (cz x y) * dy) -
        (x * (dx ^ 2 - dy ^ 2) + 2 * y * dx * dy) / (2 * (x ^ 2 + y ^ 2)) =
      (Rz (cz x y) (cz dx dy)).re := by
  have hxy : x ^ 2 + y ^ 2 ≠ 0 := by positivity
  unfold Phi
  rw [cz_add]
  unfold Rz
  simp only [sub_re]
  have e1 : ((Complex.log (cz x y) + 1) * cz dx dy).re =
      (Real.log ‖cz x y‖ + 1) * dx - arg (cz x y) * dy := by
    rw [mul_re, add_re, add_im, log_re, log_im]
    simp [cz]
  have e2 : (cz dx dy ^ 2 / (2 * cz x y)).re =
      (x * (dx ^ 2 - dy ^ 2) + 2 * y * dx * dy) / (2 * (x ^ 2 + y ^ 2)) := by
    have hxy' : x * x + y * y ≠ 0 := by
      intro h0; apply hxy; linarith
    rw [div_re]
    simp [pow_two, normSq_apply, cz]
    field_simp
    ring
  rw [e1, e2]

/-- The cubic Taylor bound for Φ in real coordinates, for x > 0 and x + Δx ≥ 0. -/
theorem phi_taylor {x y : ℝ} (hx : 0 < x) {dx : ℝ} (hxd : 0 ≤ x + dx) (dy : ℝ) :
    |Phi (x + dx) (y + dy) - Phi x y - ((Real.log ‖cz x y‖ + 1) * dx - arg (cz x y) * dy) -
        (x * (dx ^ 2 - dy ^ 2) + 2 * y * dx * dy) / (2 * (x ^ 2 + y ^ 2))| ≤
      100 * (|dx| + |dy|) ^ 3 / (x ^ 2 + y ^ 2) := by
  rw [phi_expand hx dx dy]
  have hz : 0 < (cz x y).re := hx
  have hzh : 0 ≤ (cz x y + cz dx dy).re := by rw [← cz_add]; exact hxd
  have hT := taylor_cubic hz hzh
  have hh : ‖cz dx dy‖ ≤ |dx| + |dy| := norm_le_abs_re_add_abs_im _
  rw [cz_sq_norm] at hT
  have hxy : 0 < x ^ 2 + y ^ 2 := by positivity
  calc |(Rz (cz x y) (cz dx dy)).re| ≤ ‖Rz (cz x y) (cz dx dy)‖ := abs_re_le_norm _
    _ ≤ 100 * ‖cz dx dy‖ ^ 3 / (x ^ 2 + y ^ 2) := hT
    _ ≤ _ := by gcongr

/-! ### Bounds and measurability -/

/-- Φ(x, 0) = x log x for x ≥ 0. -/
lemma phi_real {x : ℝ} (hx : 0 ≤ x) : Phi x 0 = x * Real.log x := by
  rw [phi_eq]
  have e : ‖cz x 0‖ = x := by
    have h := cz_sq_norm x 0
    rw [zero_pow two_ne_zero, add_zero] at h
    exact (pow_left_inj₀ (norm_nonneg _) hx two_ne_zero).mp h
  rw [e]
  ring

/-- Φ ≥ x log x − (π/2)|y| on the closed half plane. -/
theorem phi_lower {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    x * Real.log x - Real.pi / 2 * |y| ≤ Phi x y := by
  rw [phi_eq]
  have h1 : x * Real.log x ≤ x * Real.log ‖cz x y‖ := by
    rcases hx.eq_or_lt with h | h
    · subst h; simp
    · have hxz : x ≤ ‖cz x y‖ := by
        have h2 := abs_re_le_norm (cz x y)
        simp only [cz] at h2
        rwa [abs_of_pos h] at h2
      exact mul_le_mul_of_nonneg_left (Real.log_le_log h hxz) hx
  have harg : |arg (cz x y)| ≤ Real.pi / 2 := abs_arg_le_pi_div_two_iff.2 hx
  have h3 : y * arg (cz x y) ≤ Real.pi / 2 * |y| := by
    calc y * arg (cz x y) ≤ |y * arg (cz x y)| := le_abs_self _
      _ = |y| * |arg (cz x y)| := abs_mul _ _
      _ ≤ |y| * (Real.pi / 2) := mul_le_mul_of_nonneg_left harg (abs_nonneg _)
      _ = _ := by ring
  linarith

/-- x log x ≥ −1 for x ≥ 0. -/
lemma xlogx_ge {x : ℝ} (hx : 0 ≤ x) : -1 ≤ x * Real.log x := by
  rcases hx.eq_or_lt with h | h
  · subst h; simp
  · have h1 := Real.one_sub_inv_le_log_of_pos h
    have h2 : x * (1 - x⁻¹) = x - 1 := by field_simp
    nlinarith

/-- Quadratic growth: |Φ(x, y)| ≤ 4(1 + x² + y²). -/
theorem phi_growth (x y : ℝ) : |Phi x y| ≤ 4 * (1 + x ^ 2 + y ^ 2) := by
  have h1 : |Phi x y| ≤ ‖Fz (cz x y)‖ := abs_re_le_norm _
  have h2 := Fz_norm_le (cz x y)
  have h3 := cz_sq_norm x y
  set t := ‖cz x y‖
  have ht : 0 ≤ t := norm_nonneg _
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have h4 : Real.pi * t ≤ 3.15 * ((1 + t ^ 2) / 2) := by nlinarith [sq_nonneg (t - 1)]
  nlinarith

lemma cz_meas : Measurable fun p : ℝ × ℝ => cz p.1 p.2 :=
  Complex.measurableEquivRealProd.symm.measurable

lemma Fz_meas : Measurable Fz := measurable_id.mul Complex.measurable_log

/-- Φ is measurable on ℝ². -/
theorem phi_meas : Measurable fun p : ℝ × ℝ => Phi p.1 p.2 := by
  have h := Complex.measurable_re.comp (Fz_meas.comp cz_meas)
  exact h

end TetrominoDeposition.Cell.Edge
