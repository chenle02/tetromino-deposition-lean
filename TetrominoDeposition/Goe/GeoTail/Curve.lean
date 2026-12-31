/-
Le Chen. T4 of the short route, seventh part: the slope of the potential is convex. The
derivative of the slope increases at rate at least (m + n) / 2. It has a zero for directions
near the ray, and removing columns raises it.
-/
module

public import TetrominoDeposition.Goe.GeoTail.Shape
import Mathlib.Tactic

@[expose] public section
noncomputable section

set_option autoImplicit false

open Set

namespace TetrominoDeposition.Goe.GeoTail

/-- The fall of the mean label step. -/
def fall (x : ℝ) : ℝ := 3 / 4 * Real.exp (-x) / (1 - 3 / 4 * Real.exp (-x)) ^ 2

/-- The rise of the mean of the other step. -/
def rise (x : ℝ) : ℝ := 2 / 3 * Real.exp x / (1 - 2 / 3 * Real.exp x) ^ 2

/-- The derivative of the slope. -/
def curve (m n x : ℝ) : ℝ := n * rise x - m * fall x

lemma slope_deriv {m n x : ℝ} (h : |x| ≤ 1 / 10) : HasDerivAt (slope m n) (curve m n x) x := by
  obtain ⟨a, b⟩ := ratio_near h
  have a' : 1 - 3 / 4 * Real.exp (-x) ≠ 0 := by linarith
  have b' : 1 - 2 / 3 * Real.exp x ≠ 0 := by linarith
  have e1 : HasDerivAt (fun x => 3 / 4 * Real.exp (-x)) (-(3 / 4 * Real.exp (-x))) x :=
    (((hasDerivAt_neg x).exp).const_mul (3 / 4 : ℝ)).congr_deriv (by ring)
  have e2 : HasDerivAt (fun x => 2 / 3 * Real.exp x) (2 / 3 * Real.exp x) x :=
    (Real.hasDerivAt_exp x).const_mul (2 / 3 : ℝ)
  have := ((e1.fun_div (e1.const_sub 1) a').const_mul m).add
    ((e2.fun_div (e2.const_sub 1) b').const_mul n)
  refine this.congr_deriv ?_
  unfold curve rise fall
  field_simp
  ring

/-- s / (1 - s)² increases at least as fast as s. -/
lemma ratio_gain {s t : ℝ} (s0 : 0 ≤ s) (st : s ≤ t) (t1 : t < 1) :
    t - s ≤ t / (1 - t) ^ 2 - s / (1 - s) ^ 2 := by
  have p : 0 < 1 - t := by linarith
  have a : 1 / (1 - s) ^ 2 ≤ 1 / (1 - t) ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ p.le (by linarith) 2)
  have b : 1 ≤ 1 / (1 - t) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have c := mul_le_mul_of_nonneg_left a s0
  have d := mul_le_mul_of_nonneg_left b (sub_nonneg.2 st)
  rw [div_eq_mul_one_div t, div_eq_mul_one_div s]
  linarith

/-- The exponential increases at rate at least 3/4 on the interval in use. -/
lemma exp_gain {x y : ℝ} (hx : -(1 / 10) ≤ x) (xy : x ≤ y) :
    3 / 4 * (y - x) ≤ Real.exp y - Real.exp x := by
  have a := Real.add_one_le_exp (y - x)
  have b := Real.add_one_le_exp x
  have c : Real.exp y = Real.exp x * Real.exp (y - x) := by rw [← Real.exp_add]; ring_nf
  have := mul_le_mul_of_nonneg_left a (Real.exp_pos x).le
  have := mul_le_mul_of_nonneg_right (by linarith : 3 / 4 ≤ Real.exp x) (sub_nonneg.2 xy)
  rw [c]; linarith

lemma rise_gain {x y : ℝ} (hx : -(1 / 10) ≤ x) (xy : x ≤ y) (hy : y ≤ 1 / 10) :
    1 / 2 * (y - x) ≤ rise y - rise x := by
  have a := (ratio_near (x := y) (abs_le.2 ⟨by linarith, hy⟩)).2
  have g := exp_gain hx xy
  have := ratio_gain (s := 2 / 3 * Real.exp x) (t := 2 / 3 * Real.exp y) (by positivity)
    (by linarith) (by linarith)
  unfold rise
  linarith

lemma fall_gain {x y : ℝ} (hx : -(1 / 10) ≤ x) (xy : x ≤ y) (hy : y ≤ 1 / 10) :
    1 / 2 * (y - x) ≤ fall x - fall y := by
  have a := (ratio_near (x := x) (abs_le.2 ⟨hx, by linarith⟩)).1
  have g := exp_gain (x := -y) (y := -x) (by linarith) (by linarith)
  have := ratio_gain (s := 3 / 4 * Real.exp (-y)) (t := 3 / 4 * Real.exp (-x)) (by positivity)
    (by linarith) (by linarith)
  unfold fall
  linarith

/-- **Convexity of the slope.** -/
theorem curve_gain {m n x y : ℝ} (m0 : 0 ≤ m) (n0 : 0 ≤ n) (hx : -(1 / 10) ≤ x) (xy : x ≤ y)
    (hy : y ≤ 1 / 10) : (m + n) / 2 * (y - x) ≤ curve m n y - curve m n x := by
  have a := mul_le_mul_of_nonneg_left (rise_gain hx xy hy) n0
  have b := mul_le_mul_of_nonneg_left (fall_gain hx xy hy) m0
  unfold curve
  linarith

lemma fall_ge {x : ℝ} (h : |x| ≤ 1 / 10) : 1 / 2 ≤ fall x := by
  have a := (ratio_near h).1
  have b := Real.add_one_le_exp (-x)
  have c := (abs_le.1 h).2
  have := ratio_gain (s := 0) (t := 3 / 4 * Real.exp (-x)) le_rfl (by positivity) (by linarith)
  unfold fall
  simp only [zero_div, sub_zero] at this
  linarith

lemma rise_ge {x : ℝ} (h : |x| ≤ 1 / 10) : 1 / 2 ≤ rise x := by
  have a := (ratio_near h).2
  have b := Real.add_one_le_exp x
  have c := (abs_le.1 h).1
  have := ratio_gain (s := 0) (t := 2 / 3 * Real.exp x) le_rfl (by positivity) (by linarith)
  unfold rise
  simp only [zero_div, sub_zero] at this
  linarith

/-- Without p columns the derivative of the slope is larger by at least p / 2. -/
lemma curve_columns {m n p x : ℝ} (p0 : 0 ≤ p) (h : |x| ≤ 1 / 10) :
    curve m n x + p / 2 ≤ curve (m - p) n x := by
  have := mul_le_mul_of_nonneg_left (fall_ge h) p0
  unfold curve
  linarith

/-- Without p rows it is smaller by at least p / 2. -/
lemma curve_rows {m n p x : ℝ} (p0 : 0 ≤ p) (h : |x| ≤ 1 / 10) :
    curve m (n - p) x ≤ curve m n x - p / 2 := by
  have := mul_le_mul_of_nonneg_left (rise_ge h) p0
  unfold curve
  linarith

lemma curve_zero (m n : ℝ) : curve m n 0 = 6 * n - 12 * m := by
  unfold curve rise fall
  simp only [neg_zero, Real.exp_zero]
  ring

/-! ### The best parameter -/

/-- The mean value theorem for the slope. -/
lemma slope_mean {m n x y : ℝ} (hx : -(1 / 10) ≤ x) (xy : x < y) (hy : y ≤ 1 / 10) :
    ∃ t ∈ Ioo x y, slope m n y - slope m n x = curve m n t * (y - x) := by
  have d (t : ℝ) (ht : t ∈ Icc x y) : HasDerivAt (slope m n) (curve m n t) t :=
    slope_deriv (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  obtain ⟨t, ht, e⟩ := exists_hasDerivAt_eq_slope (slope m n) (curve m n) xy
    (fun t ht => (d t ht).continuousAt.continuousWithinAt) fun t ht => d t (Ioo_subset_Icc_self ht)
  exact ⟨t, ht, by rw [e, div_mul_cancel₀ _ (by linarith)]⟩

lemma rise_continuous {z : ℝ} (h : |z| ≤ 1 / 10) : ContinuousAt rise z := by
  have c : ContinuousAt (fun x : ℝ => 2 / 3 * Real.exp x) z := by fun_prop
  have d : ContinuousAt (fun x : ℝ => (1 - 2 / 3 * Real.exp x) ^ 2) z := by fun_prop
  have e : (1 - 2 / 3 * Real.exp z) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith [(ratio_near h).2])
  exact c.div₀ d e

lemma fall_continuous {z : ℝ} (h : |z| ≤ 1 / 10) : ContinuousAt fall z := by
  have c : ContinuousAt (fun x : ℝ => 3 / 4 * Real.exp (-x)) z := by fun_prop
  have d : ContinuousAt (fun x : ℝ => (1 - 3 / 4 * Real.exp (-x)) ^ 2) z := by fun_prop
  have e : (1 - 3 / 4 * Real.exp (-z)) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith [(ratio_near h).1])
  exact c.div₀ d e

lemma curve_continuous (m n : ℝ) :
    ContinuousOn (curve m n) (Icc (-(1 / 20) : ℝ) (1 / 20 : ℝ)) := by
  intro z hz
  have h : |z| ≤ 1 / 10 := abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩
  exact ((continuousAt_const.mul (rise_continuous h)).sub
    (continuousAt_const.mul (fall_continuous h))).continuousWithinAt

/-- The best parameter exists near the ray, at distance at most 2 |6 n - 12 m| / (m + n). -/
lemma zero_exists {m n : ℝ} (m0 : 0 ≤ m) (n0 : 0 ≤ n)
    (h : |6 * n - 12 * m| ≤ (m + n) / 40) :
    ∃ z : ℝ, |z| ≤ 1 / 20 ∧ curve m n z = 0 ∧ (m + n) / 2 * |z| ≤ |6 * n - 12 * m| := by
  have c0 := curve_zero m n
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have g1 := curve_gain m0 n0 (x := -(1 / 20)) (y := 0) (by norm_num) (by norm_num) (by norm_num)
  have g2 := curve_gain m0 n0 (x := 0) (y := 1 / 20) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨z, hz, e⟩ := intermediate_value_Icc (by norm_num : (-(1 / 20) : ℝ) ≤ 1 / 20)
    (curve_continuous m n) (show (0 : ℝ) ∈ Icc _ _ from ⟨by linarith, by linarith⟩)
  refine ⟨z, abs_le.2 hz, e, ?_⟩
  rw [← c0]
  rcases le_total z 0 with p | p
  · have b := curve_gain m0 n0 (x := z) (y := 0) (by linarith [hz.1]) p (by norm_num)
    rw [abs_of_nonpos p]
    linarith [le_abs_self (curve m n 0)]
  · have b := curve_gain m0 n0 (x := 0) (y := z) (by norm_num) p (by linarith [hz.2])
    rw [abs_of_nonneg p]
    linarith [neg_abs_le (curve m n 0)]

/-- At the best parameter the slope is smallest. -/
theorem slope_ge {m n x z : ℝ} (m0 : 0 ≤ m) (n0 : 0 ≤ n) (hx : |x| ≤ 1 / 10) (hz : |z| ≤ 1 / 10)
    (e : curve m n z = 0) : slope m n z ≤ slope m n x := by
  obtain ⟨x1, x2⟩ := abs_le.1 hx
  obtain ⟨z1, z2⟩ := abs_le.1 hz
  rcases lt_trichotomy z x with p | p | p
  · obtain ⟨y, hy, d⟩ := slope_mean (m := m) (n := n) z1 p x2
    have a := curve_gain m0 n0 z1 hy.1.le (by linarith [hy.2])
    have a' : 0 ≤ (m + n) / 2 * (y - z) := mul_nonneg (by linarith) (by linarith [hy.1])
    have := mul_nonneg (by linarith : 0 ≤ curve m n y) (by linarith : 0 ≤ x - z)
    linarith
  · rw [p]
  · obtain ⟨y, hy, d⟩ := slope_mean (m := m) (n := n) x1 p z2
    have a := curve_gain m0 n0 (by linarith [hy.1]) hy.2.le z2
    have a' : 0 ≤ (m + n) / 2 * (z - y) := mul_nonneg (by linarith) (by linarith [hy.2])
    have := mul_nonneg (by linarith : 0 ≤ -curve m n y) (by linarith : 0 ≤ z - x)
    linarith

/-- The slope at the best parameter z is below the slope at 0 by at most |z| |curve 0|. -/
lemma slope_drop {m n z : ℝ} (m0 : 0 ≤ m) (n0 : 0 ≤ n) (hz : |z| ≤ 1 / 10) :
    slope m n 0 - slope m n z ≤ |z| * |curve m n 0| := by
  obtain ⟨z1, z2⟩ := abs_le.1 hz
  rcases lt_trichotomy z 0 with p | p | p
  · obtain ⟨y, hy, d⟩ := slope_mean (m := m) (n := n) z1 p (by norm_num)
    have a := curve_gain m0 n0 (by linarith [hy.1]) hy.2.le (by norm_num)
    have a' : 0 ≤ (m + n) / 2 * (0 - y) := mul_nonneg (by linarith) (by linarith [hy.2])
    rw [d, abs_of_neg p, mul_comm, zero_sub]
    exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self (curve m n 0)]) (by linarith)
  · simp [p]
  · obtain ⟨y, hy, d⟩ := slope_mean (m := m) (n := n) (by norm_num : -(1 / 10) ≤ (0 : ℝ)) p z2
    have a := curve_gain m0 n0 (by norm_num) hy.1.le (by linarith [hy.2])
    have a' : 0 ≤ (m + n) / 2 * (y - 0) := mul_nonneg (by linarith) (by linarith [hy.1])
    have := mul_le_mul_of_nonneg_left (by linarith [neg_abs_le (curve m n 0)] :
      -curve m n y ≤ |curve m n 0|) p.le
    rw [abs_of_pos p]
    linarith

/-- **The best parameter** near the ray, and the slope there. -/
theorem best_exists {m n : ℝ} (m0 : 0 ≤ m) (n0 : 0 ≤ n) (N : 0 < m + n)
    (h : |6 * n - 12 * m| ≤ (m + n) / 40) :
    ∃ z : ℝ, |z| ≤ 1 / 20 ∧ curve m n z = 0 ∧
      3 * m + 2 * n - 2 * (6 * n - 12 * m) ^ 2 / (m + n) ≤ slope m n z := by
  obtain ⟨z, hz, e, k⟩ := zero_exists m0 n0 h
  have d := slope_drop (z := z) m0 n0 (by linarith)
  have s0 : slope m n 0 = 3 * m + 2 * n := by
    unfold slope; simp only [neg_zero, Real.exp_zero]; ring
  rw [s0, curve_zero] at d
  refine ⟨z, hz, e, ?_⟩
  have : |z| * |6 * n - 12 * m| ≤ 2 * (6 * n - 12 * m) ^ 2 / (m + n) := by
    rw [le_div_iff₀ N, ← sq_abs (6 * n - 12 * m)]
    have := mul_le_mul_of_nonneg_right k (abs_nonneg (6 * n - 12 * m))
    linarith
  linarith

/-- **The second difference of the potential** is the exponent of the first side estimate. -/
theorem pot_second {m n x r k : ℝ} (r0 : 0 < r) (h1 : -(1 / 10) ≤ x - 2 * r) (h2 : x ≤ 1 / 10)
    (h : ∀ y ∈ Icc (x - 2 * r) x, k ≤ curve m n y) :
    2 * pot m n (x - r) - pot m n x - pot m n (x - 2 * r) ≤ -(k * r ^ 2) := by
  have near (y : ℝ) (a : x - 2 * r ≤ y) (b : y ≤ x) : |y| ≤ 1 / 10 :=
    abs_le.2 ⟨by linarith, by linarith⟩
  have d (y : ℝ) (a : x - 2 * r ≤ y) (b : y ≤ x - r) :
      HasDerivAt (fun y => pot m n (y + r) - pot m n y) (slope m n (y + r) - slope m n y) y :=
    ((pot_deriv (near (y + r) (by linarith) (by linarith))).comp_add_const y r).sub
      (pot_deriv (near y a (by linarith)))
  obtain ⟨y, hy, e⟩ := exists_hasDerivAt_eq_slope (fun y => pot m n (y + r) - pot m n y)
    (fun y => slope m n (y + r) - slope m n y) (by linarith : x - 2 * r < x - r)
    (fun y hy => (d y hy.1 hy.2).continuousAt.continuousWithinAt) fun y hy => d y hy.1.le hy.2.le
  obtain ⟨t, ht, f⟩ := exists_hasDerivAt_eq_slope (slope m n) (curve m n)
    (by linarith : y < y + r)
    (fun t ht => (slope_deriv (near t (by linarith [hy.1, ht.1]) (by linarith [hy.2, ht.2]))
      ).continuousAt.continuousWithinAt)
    fun t ht => slope_deriv (near t (by linarith [hy.1, ht.1]) (by linarith [hy.2, ht.2]))
  have c := h t ⟨by linarith [hy.1, ht.1], by linarith [hy.2, ht.2]⟩
  rw [add_sub_cancel_left, eq_div_iff r0.ne'] at f
  rw [show x - r - (x - 2 * r) = r by ring, eq_div_iff r0.ne'] at e
  simp only [show x - r + r = x by ring, show x - 2 * r + r = x - r by ring] at e
  have := mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ r ^ 2)
  nlinarith

end TetrominoDeposition.Goe.GeoTail
