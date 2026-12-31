/-
Le Chen. T4 of the short route, third part: the shape in direction 1/3, without probability.
The logarithm of the exponential moment is the increment of `pot`; its slope at the ratios 3/4
and 2/3 is the centring 2 L + d up to a constant, and one choice of the parameter serves all
offsets.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

@[expose] public section
noncomputable section

set_option autoImplicit false

open Set

namespace TetrominoDeposition.Goe.GeoTail

/-- The potential, in the deviation x of the logarithm of the label ratio (3/4) exp (-x). -/
def pot (m n x : ℝ) : ℝ :=
  m * Real.log (1 - 3 / 4 * Real.exp (-x)) - n * Real.log (1 - 2 / 3 * Real.exp x)

/-- Its slope, the mean height at the parameter x. -/
def slope (m n x : ℝ) : ℝ :=
  m * (3 / 4 * Real.exp (-x) / (1 - 3 / 4 * Real.exp (-x))) +
    n * (2 / 3 * Real.exp x / (1 - 2 / 3 * Real.exp x))

lemma exp_near {x : ℝ} (h : |x| ≤ 1 / 10) :
    |Real.exp x - 1 - x| ≤ x ^ 2 ∧ |Real.exp x - 1| ≤ 11 / 10 * |x| := by
  have a := Real.abs_exp_sub_one_sub_id_le (x := x) (by linarith)
  refine ⟨a, ?_⟩
  have b : x ^ 2 ≤ 1 / 10 * |x| := by
    rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right h (abs_nonneg x)
  have c := abs_add_le (Real.exp x - 1 - x) x
  rw [sub_add_cancel] at c
  linarith

/-- The two ratios stay away from one. -/
lemma ratio_near {x : ℝ} (h : |x| ≤ 1 / 10) :
    1 / 10 ≤ 1 - 3 / 4 * Real.exp (-x) ∧ 1 / 10 ≤ 1 - 2 / 3 * Real.exp x := by
  have a := (exp_near h).2
  have b := (exp_near (x := -x) (by rwa [abs_neg])).2
  rw [abs_neg] at b
  have := (abs_le.1 a).2
  have := (abs_le.1 b).2
  constructor <;> linarith

lemma pot_deriv {m n x : ℝ} (h : |x| ≤ 1 / 10) : HasDerivAt (pot m n) (slope m n x) x := by
  obtain ⟨a, b⟩ := ratio_near h
  have d1 : HasDerivAt (fun x => 1 - 3 / 4 * Real.exp (-x)) (3 / 4 * Real.exp (-x)) x := by
    have := (((hasDerivAt_neg x).exp).const_mul (3 / 4 : ℝ)).const_sub 1
    exact this.congr_deriv (by ring)
  have d2 : HasDerivAt (fun x => 1 - 2 / 3 * Real.exp x) (-(2 / 3 * Real.exp x)) x :=
    ((Real.hasDerivAt_exp x).const_mul (2 / 3 : ℝ)).const_sub 1
  have := ((d1.log (by linarith)).const_mul m).sub ((d2.log (by linarith)).const_mul n)
  exact this.congr_deriv (by unfold slope; ring)

/-- **The slope to second order.** At x = 0 it is 3 m + 2 n. -/
lemma slope_le {m n x : ℝ} (m0 : 0 ≤ m) (n0 : 0 ≤ n) (h : |x| ≤ 1 / 10) :
    slope m n x ≤ 3 * m + 2 * n + (6 * n - 12 * m) * x + 500 * (m + n) * x ^ 2 := by
  have key (e : ℝ) (y : ℝ) (h1 : |e - 1 - y| ≤ y ^ 2) (h2 : |e - 1| ≤ 11 / 10 * |y|) :
      (e - 1) ^ 2 ≤ 121 / 100 * y ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [sq_abs, mul_pow, sq_abs] at this
    linarith
  obtain ⟨a, b⟩ := ratio_near h
  obtain ⟨p1, p2⟩ := exp_near h
  obtain ⟨q1, q2⟩ := exp_near (x := -x) (by rwa [abs_neg])
  have s1 := key _ _ p1 p2
  have s2 := key _ _ q1 q2
  have u1 := (abs_le.1 p1).2
  have u2 := (abs_le.1 q1).2
  rw [neg_sq] at s2 u2
  have x0 := sq_nonneg x
  have f1 : 3 / 4 * Real.exp (-x) / (1 - 3 / 4 * Real.exp (-x)) ≤ 3 - 12 * x + 500 * x ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    set e := Real.exp (-x)
    have : 0 ≤ (3 - 12 * x + 500 * x ^ 2 - (3 + 12 * (e - 1))) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left a (by linarith : (0:ℝ) ≤ 488 * x ^ 2),
      mul_nonneg (by linarith : (0:ℝ) ≤ -12 * x + 12 * x ^ 2 - 12 * (e - 1))
        (by linarith : (0:ℝ) ≤ 1 - 3 / 4 * e)]
  have f2 : 2 / 3 * Real.exp x / (1 - 2 / 3 * Real.exp x) ≤ 2 + 6 * x + 500 * x ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    set e := Real.exp x
    nlinarith [mul_le_mul_of_nonneg_left b (by linarith : (0:ℝ) ≤ 494 * x ^ 2),
      mul_nonneg (by linarith : (0:ℝ) ≤ 6 * x + 6 * x ^ 2 - 6 * (e - 1))
        (by linarith : (0:ℝ) ≤ 1 - 2 / 3 * e)]
  rw [slope]
  have g1 := mul_le_mul_of_nonneg_left f1 m0
  have g2 := mul_le_mul_of_nonneg_left f2 n0
  linarith

/-- The increment of the potential over an interval on which the slope is at most M. -/
lemma pot_le {m n x y M : ℝ} (xy : x < y) (hx : -(1 / 10) ≤ x) (hy : y ≤ 1 / 10)
    (h : ∀ z ∈ Icc x y, slope m n z ≤ M) : pot m n y - pot m n x ≤ (y - x) * M := by
  have d (z : ℝ) (hz : z ∈ Icc x y) : HasDerivAt (pot m n) (slope m n z) z :=
    pot_deriv (abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩)
  obtain ⟨z, hz, e⟩ := exists_hasDerivAt_eq_slope (pot m n) (slope m n) xy
    (fun z hz => (d z hz).continuousAt.continuousWithinAt) fun z hz => d z (Ioo_subset_Icc_self hz)
  have := h z (Ioo_subset_Icc_self hz)
  rw [e, div_le_iff₀ (by linarith)] at this
  linarith

/-- **One parameter for all offsets.** For d label steps out of L there is an interval of length
r = 1 / (20 L^(1/3)) near zero over which the mean slope is below the centring by the curvature,
up to 14 L^(1/3). -/
theorem interval_exists {L d : ℝ} (hL : 1 ≤ L) (d0 : 0 ≤ d) (dL : d ≤ L) :
    ∃ x : ℝ, -(1 / 10) ≤ x ∧ x + 1 / (20 * L ^ (1 / 3 : ℝ)) ≤ 1 / 10 ∧
      pot (d + 1) (L - d + 1) (x + 1 / (20 * L ^ (1 / 3 : ℝ))) - pot (d + 1) (L - d + 1) x ≤
        1 / (20 * L ^ (1 / 3 : ℝ)) *
          (2 * L + d - (3 * d - L) ^ 2 / (1000 * L) + 14 * L ^ (1 / 3 : ℝ)) := by
  set q := L ^ (1 / 3 : ℝ) with hq
  have q1 : 1 ≤ q := Real.one_le_rpow hL (by norm_num)
  have q3 : q ^ 3 = L := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  set r := 1 / (20 * q) with hr
  have r0 : 0 < r := by positivity
  have r1 : r ≤ 1 / 20 := by
    rw [hr]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have rq : r * q = 1 / 20 := by rw [hr]; field_simp
  have Lr : L * r ^ 2 = q / 400 := by
    rw [← q3, hr]; field_simp; norm_num
  set D := 3 * d - L with hD
  have D1 : |D| ≤ 2 * L := abs_le.2 ⟨by linarith, by linarith⟩
  set g := |D| / (1000 * L) with hg
  have L0 : 0 < L := by linarith
  have g0 : 0 ≤ g := by positivity
  have g1 : g ≤ 1 / 500 := by rw [hg, div_le_iff₀ (by positivity)]; linarith
  have gD : g * |D| = D ^ 2 / (1000 * L) := by rw [hg, ← sq_abs D]; ring
  have Lg : L * g ^ 2 = D ^ 2 / (1000000 * L) := by
    rw [hg, div_pow, sq_abs]; field_simp; norm_num
  have X0 : 0 ≤ D ^ 2 / (1000000 * L) := by positivity
  have X1 : D ^ 2 / (1000 * L) = 1000 * (D ^ 2 / (1000000 * L)) := by field_simp; norm_num
  -- the bound of the slope at a point z whose distance from zero is between g and g + r
  have main (z : ℝ) (h1 : D * z = |D| * |z|) (h2 : g ≤ |z|) (h3 : |z| ≤ g + r) :
      slope (d + 1) (L - d + 1) z ≤ 2 * L + d - D ^ 2 / (1000 * L) + 14 * q := by
    have s := slope_le (m := d + 1) (n := L - d + 1) (x := z) (by linarith) (by linarith)
      (by linarith)
    have e : (6 * (L - d + 1) - 12 * (d + 1)) * z = -6 * (D * z) - 6 * z := by rw [hD]; ring
    have z2 : z ^ 2 ≤ 2 * g ^ 2 + 2 * r ^ 2 := by
      rw [← sq_abs]; nlinarith [sq_nonneg (g - r), abs_nonneg z]
    have z3 : -6 * z ≤ 1 := by linarith [neg_abs_le z]
    have k1 : g * |D| ≤ |D| * |z| := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg D)
    have k2 : (d + 1 + (L - d + 1)) * z ^ 2 ≤ 3 * L * (2 * g ^ 2 + 2 * r ^ 2) :=
      mul_le_mul (by linarith) z2 (sq_nonneg z) (by linarith)
    rw [e, h1] at s
    nlinarith
  rcases le_total 0 D with p | p
  · refine ⟨g, by linarith, by linarith, ?_⟩
    have := pot_le (m := d + 1) (n := L - d + 1) (x := g) (y := g + r) (by linarith) (by linarith)
      (by linarith) (M := _) fun z hz => main z
        (by rw [abs_of_nonneg p, abs_of_nonneg (g0.trans hz.1)])
        (hz.1.trans (le_abs_self z)) (by rw [abs_of_nonneg (g0.trans hz.1)]; exact hz.2)
    rwa [add_sub_cancel_left] at this
  · refine ⟨-g - r, by linarith, by linarith, ?_⟩
    have := pot_le (m := d + 1) (n := L - d + 1) (x := -g - r) (y := -g - r + r) (by linarith)
      (by linarith) (by linarith) (M := _) fun z hz => by
        have z0 : z ≤ 0 := by linarith [hz.2]
        exact main z (by rw [abs_of_nonpos p, abs_of_nonpos z0]; ring)
          (by rw [abs_of_nonpos z0]; linarith [hz.2]) (by rw [abs_of_nonpos z0]; linarith [hz.1])
    rwa [add_sub_cancel_left] at this

end TetrominoDeposition.Goe.GeoTail
