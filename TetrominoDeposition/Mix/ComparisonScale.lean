/-
Le Chen. The scales of two ages, and the physical units of a sticky loss.
Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.DisplacementTarget
public import TetrominoDeposition.Mix.GapTarget
public import TetrominoDeposition.Speed.StrictSpeedClosure

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix

open Ages (Diagram)

variable {S : Type*} [MeasurableSpace S] {X : Diagram S} {s t A B : ℝ}

lemma IsScale.pos (h : IsScale X s A) : 0 < A := one_pos.trans_le h.1

/-- The slope of the gain at the scale is A²/s. -/
lemma IsScale.slope (h : IsScale X s A) (hs : 0 < s) :
    (X.speed (1 / A) - X.speed 0) / (1 / A) = A ^ 2 / s := by
  have hA := h.pos
  have h2 := h.2
  rw [div_div_eq_mul_div, div_one, eq_div_iff hs.ne']
  linear_combination A * h2

/-- The gain over the slope is nondecreasing. -/
lemma gain_slope_mono (X : Diagram S) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (X.speed x - X.speed 0) / x ≤ (X.speed y - X.speed 0) / y := by
  have h := (Speed.speed_convex X).secant_mono (a := 0) (mem_univ _) (mem_univ x) (mem_univ y)
    hx.ne' (hx.trans_le hxy).ne' hxy
  simpa using h

/-- The scale is nondecreasing in the age. -/
lemma IsScale.mono (hs : IsScale X s A) (ht : IsScale X t B) (s0 : 0 < s) (hst : s ≤ t) :
    A ≤ B := by
  by_contra hlt
  push Not at hlt
  have hA := hs.pos
  have hB := ht.pos
  have h := gain_slope_mono X (one_div_pos.2 hA) (one_div_le_one_div_of_le hB hlt.le)
  rw [hs.slope s0, ht.slope (s0.trans_le hst)] at h
  have h1 : B ^ 2 / t ≤ B ^ 2 / s := div_le_div_of_nonneg_left (by positivity) s0 hst
  have h2 : B ^ 2 / s < A ^ 2 / s := div_lt_div_of_pos_right (by nlinarith) s0
  linarith

/-- The width of the age s is at most the sum of the widths of its j equal parts. -/
lemma IsScale.pieces {j : ℕ} (hj : 1 ≤ j) (hs : IsScale X (s / j) A) (ht : IsScale X s B)
    (s0 : 0 < s) : B ^ 2 ≤ j * A ^ 2 := by
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hj0 : (0 : ℝ) < j := one_pos.trans_le hj1
  have p0 : 0 < s / j := div_pos s0 hj0
  have hAB := hs.mono ht p0 (div_le_self s0.le hj1)
  have h := gain_slope_mono X (one_div_pos.2 ht.pos) (one_div_le_one_div_of_le hs.pos hAB)
  rw [hs.slope p0, ht.slope s0, div_div_eq_mul_div, div_le_div_iff_of_pos_right s0] at h
  linarith

/-- On every diagram the scale exists from the age on at which it is one. -/
lemma scale_from (X : Diagram S) (hs : 0 < s) (h : 1 ≤ s * (X.speed 1 - X.speed 0)) :
    ∃ A, IsScale X s A := by
  have hf : ContinuousOn (fun l => l * (X.speed l - X.speed 0)) (Icc 0 1) :=
    (continuous_id.mul ((Speed.speed_cont X).sub continuous_const)).continuousOn
  obtain ⟨l, hl, he⟩ := intermediate_value_Icc zero_le_one hf
    (show 1 / s ∈ Icc _ _ from ⟨by simpa using hs.le, by
      change 1 / s ≤ 1 * (X.speed 1 - X.speed 0)
      rw [one_mul, div_le_iff₀ hs]
      linarith⟩)
  have he' : l * (X.speed l - X.speed 0) = 1 / s := he
  have hl0 : 0 < l := hl.1.lt_of_ne fun h => by
    rw [← h, zero_mul] at he'
    exact (one_div_pos.2 hs).ne he'
  refine ⟨1 / l, (one_le_div hl0).2 hl.2, ?_⟩
  rw [one_div_one_div, eq_div_iff hl0.ne']
  calc s * (X.speed l - X.speed 0) * l = s * (l * (X.speed l - X.speed 0)) := by ring
    _ = 1 := by rw [he', mul_one_div_cancel hs.ne']

/-- By the gap the scale exists from an age on that is common to all fractions. -/
lemma scale_common.{v} (hg : UniformGap.{v}) : ∃ s₀ : ℝ, 1 ≤ s₀ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (s : ℝ), s₀ ≤ s → ∃ A, IsScale X s A := by
  obtain ⟨cap, ξ, q, c, C, hcap, hcap1, hξ, hq, hc, hC, hgap⟩ := hg
  have k0 : 0 < c * cap ^ q := mul_pos hc (Real.rpow_pos_of_pos hcap q)
  refine ⟨max 1 (1 / (c * cap ^ q)), le_max_left _ _, fun S _ X s hs => ?_⟩
  have s0 : 0 < s := one_pos.trans_le ((le_max_left _ _).trans hs)
  refine scale_from X s0 ?_
  have low := (hgap S X).2 cap (by rw [abs_of_pos hcap])
  rw [abs_of_pos hcap] at low
  have h := gain_slope_mono X hcap hcap1
  rw [div_one, div_le_iff₀ hcap] at h
  have g0 := (sub_pos.2 (Speed.speed_gain X one_pos)).le
  have h1 : c * cap ^ q ≤ X.speed 1 - X.speed 0 := by nlinarith
  have h2 := (div_le_iff₀ k0).1 ((le_max_right _ _).trans hs)
  exact h2.trans (mul_le_mul_of_nonneg_left h1 s0.le)

/-- The age S(x) of the book: by the gap, A ≥ x from an age on that is common to all fractions. -/
theorem scale_grows.{v} (hg : UniformGap.{v}) (x : ℝ) : ∃ s₀ : ℝ, 1 ≤ s₀ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (s A : ℝ), s₀ ≤ s → IsScale X s A →
      x ≤ A := by
  obtain ⟨cap, ξ, q, c, C, hcap, hcap1, hξ, hq, hc, hC, hgap⟩ := hg
  let y := max x (1 / cap)
  have y0 : 0 < y := (one_div_pos.2 hcap).trans_le (le_max_right _ _)
  have yp : 0 < y ^ q := Real.rpow_pos_of_pos y0 q
  refine ⟨max 1 (y * y ^ q / c + 1), le_max_left _ _, fun S _ X s A hs h => ?_⟩
  by_contra hA
  have hAy : A < y := (not_le.1 hA).trans_le (le_max_left _ _)
  have A0 : 0 < A := one_pos.trans_le h.1
  have s0 : 0 < s := one_pos.trans_le ((le_max_left _ _).trans hs)
  have b0 : 0 < 1 / y := one_div_pos.2 y0
  have b1 : 1 / y ≤ cap := (one_div_le y0 hcap).2 (le_max_right _ _)
  have low := (hgap S X).2 (1 / y) (by rw [abs_of_pos b0]; exact b1)
  rw [abs_of_pos b0, Real.div_rpow zero_le_one y0.le, Real.one_rpow] at low
  have mono : X.speed (1 / y) ≤ X.speed (1 / A) := by
    have lt : 1 / y < 1 / A := one_div_lt_one_div_of_lt A0 hAy
    have a0 : 0 < 1 / A := one_div_pos.2 A0
    have r1 : 1 / y / (1 / A) ≤ 1 := (div_le_one a0).2 lt.le
    have r0 : 0 ≤ 1 / y / (1 / A) := (div_pos b0 a0).le
    have cv := (Speed.speed_convex X).2 (mem_univ 0) (mem_univ (1 / A)) (sub_nonneg.2 r1) r0
      (sub_add_cancel 1 _)
    simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ a0.ne'] at cv
    have gain := (Speed.speed_gain X a0).le
    nlinarith
  have big : y * y ^ q / c < s := by linarith [(le_max_right 1 (y * y ^ q / c + 1)).trans hs]
  rw [div_lt_iff₀ hc] at big
  have : s * (c * (1 / y ^ q)) ≤ A := by
    rw [← h.2]
    exact mul_le_mul_of_nonneg_left (by linarith) s0.le
  have e : s * (c * (1 / y ^ q)) = s * c / y ^ q := by ring
  rw [e, div_le_iff₀ yp] at this
  nlinarith

end TetrominoDeposition.Mix
