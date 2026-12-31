/- Le Chen. Use the existing interpolation with parameter (height/3)^3.
The curve at each lattice site is exactly the label-centered, scaled walk. -/
module

public import TetrominoDeposition.Goe.GeoWalk.Lists
public import TetrominoDeposition.Goe.GeoWalk.Maximal
public import TetrominoDeposition.Goe.StationaryProfile

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology

namespace TetrominoDeposition.Goe.Geo.Tilt

open Scaling Gaussian

def param (n : ℕ) := (height n / 3)^3

lemma height_eq {n : ℕ} (hn : 0 < n) : height n / 3 = param n ^ (1/3 : ℝ) := by
  have hh := height_pos hn
  rw [param, ← Real.rpow_natCast_mul (by positivity)]
  norm_num

lemma width_eq {n : ℕ} (hn : 0 < n) : width n = param n ^ (2/3 : ℝ) := by
  have hh := height_pos hn
  rw [param, ← Real.rpow_natCast_mul (by positivity)]
  norm_num
  nlinarith [units n]

def third (n : ℕ) (ω : Sample) (i : ℤ) := (H n ω i - i) / 3

def curve (n : ℕ) (ω : Sample) : C(ℝ,ℝ) := scaledCurve (param n) (third n ω)

lemma curve_meas (n : ℕ) : Measurable (curve n) := by
  have hm := H_meas n
  exact (scaledCurve_measurable _).comp (show Measurable (third n) by unfold third; fun_prop)

lemma curve_site {n : ℕ} (hn : 0 < n) (ω : Sample) (i : ℤ) :
    curve n ω (site n 0 i) = scaledH n ω i := by
  have hw := width_pos hn
  have hx : site n 0 i = (i : ℝ) / width n := by simp [site,width]
  rw [curve, scaledCurve_apply, scaledPath, ← width_eq hn, ← height_eq hn, hx,
    mul_div_cancel₀ _ hw.ne']
  simp only [interpolated, Int.fract_intCast, Int.floor_intCast, sub_zero, one_mul,
    zero_mul, add_zero, third, scaledH]
  ring

lemma drift_scaled (p : ℝ) {n : ℕ} (hn : 0 < n) :
    width n * (drift p n - 1) = p * height n := by
  apply mul_left_cancel₀ (height_pos hn).ne'
  rw [mul_left_comm, tilt_units p hn, mul_left_comm (height n) p]
  nlinarith [congrArg (fun a => p*a) (units n)]

variable {p t e : ℝ} {n L : ℕ}

private lemma small_on_block (hn : 0 < n) (he : 0 < e) (hd : 0 < t)
    (ht : 32 * |p| ≤ e * t^2) (hl : (L : ℝ) ≤ 2 * (width n * (1/t^2)))
    (ω : Sample) (c : ℤ)
    (h : ¬ ∃ j ∈ Icc (c - 2*L : ℤ) (c - 2*L + ((4*L : ℕ) : ℤ)),
      e * height n / 8 < |fluct p n ω j - fluct p n ω (c-2*L)|) :
    oscillation (2*L) c (third n ω) < e * (height n / 3) / 2 := by
  have hh := height_pos hn
  have hs := width_pos hn
  have h₁ : width n * |drift p n - 1| = |p| * height n := by
    simpa only [abs_mul, abs_of_pos hh, abs_of_pos hs] using congrArg abs (drift_scaled p hn)
  have h₂ : 2 * L * |drift p n - 1| ≤ e * height n / 8 := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl
      (show (0:ℝ) ≤ 2 by norm_num)) (abs_nonneg _)).trans ?_
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right ht hh.le]
  unfold oscillation
  refine (Finset.sup'_lt_iff _).mpr ?_
  intro i hi
  obtain ⟨h₀,h₃⟩ := Finset.mem_Icc.mp hi
  have hi' : |(i:ℝ)| ≤ 2 * L := by
    rw [abs_le]; push_cast at h₀ h₃; exact_mod_cast And.intro h₀ h₃
  have h₄ := (mul_le_mul_of_nonneg_right hi' (abs_nonneg (drift p n-1))).trans h₂
  rw [← abs_mul] at h₄
  push Not at h
  have a := h (c+i) (by constructor <;> omega)
  have b := h c (by constructor <;> omega)
  have f := abs_le.mp a
  have g := abs_le.mp b
  have r := abs_le.mp h₄
  unfold fluct at f g
  unfold third
  push_cast at *
  rw [abs_lt]
  constructor <;> linarith [mul_pos he hh]

lemma block_tail (hn : 0 < n) (hne : m (drift p n) ≤ 4 ∧ m (-drift p n) ≤ 4)
    (he : 0 < e) (hd : 0 < t) (ht : 32 * |p| ≤ e * t^2) (hw : 40*t ≤ height n)
    (hl : (L : ℝ) ≤ 2 * (width n * (1/t^2))) (c : ℤ) :
    law p {ω | ¬ oscillation (2*L) c (third n ω) < e * (height n / 3) / 2} ≤
      ENNReal.ofReal (2 * exp (80 - (e/8)*t)) := by
  have hh := height_pos hn
  have hm := max_interval hne (c-2*L) (4*L) (e * height n / 8)
    (show 0 ≤ t/height n by positivity) ((div_le_iff₀ hh).mpr (by linarith))
  refine (measure_mono (fun ω h => by
    by_contra hc; exact h (small_on_block hn he hd ht hl ω c hc))).trans (hm.trans ?_)
  apply ENNReal.ofReal_le_ofReal
  push_cast
  rw [show t / height n * (e * height n / 8) = e / 8 * t by field_simp]
  gcongr
  field_simp
  have hu := units n
  have hL : (L : ℝ) * t^2 ≤ 2 * width n := by
    field_simp at hl
    linarith
  nlinarith [width_pos hn]

end TetrominoDeposition.Goe.Geo.Tilt
