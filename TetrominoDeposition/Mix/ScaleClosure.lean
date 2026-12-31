/-
Le Chen. The inverse scale A_s of L:mix-units, proof of `UniformScale`
from the speed gap, and the order of the scales at two ages (upper half of E:mix-14). Book,
Chapter 19.
-/
module

public import TetrominoDeposition.Mix.ScaleTarget
public import TetrominoDeposition.Speed.StrictSpeedClosure
public import TetrominoDeposition.Speed.FlatSpeed
public import TetrominoDeposition.Speed.LipschitzFromReach

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix

open Ages (Diagram)

section OneDiagram

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- K(x)/x is nondecreasing on the positive half-line, by convexity. -/
lemma gain_slope {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (X.speed x - X.speed 0) * y ≤ x * (X.speed y - X.speed 0) := by
  have hy : 0 < y := hx.trans_le hxy
  have r1 : x / y ≤ 1 := (div_le_one hy).2 hxy
  have r0 : 0 ≤ x / y := (div_pos hx hy).le
  have cv := (Speed.speed_convex X).2 (mem_univ 0) (mem_univ y) (sub_nonneg.2 r1) r0
    (sub_add_cancel 1 _)
  simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ hy.ne'] at cv
  have h := mul_le_mul_of_nonneg_right cv hy.le
  have e : ((1 - x / y) * X.speed 0 + x / y * X.speed y) * y
      = (y - x) * X.speed 0 + x * X.speed y := by field_simp
  rw [e] at h
  linarith

lemma gain_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    X.speed x - X.speed 0 ≤ X.speed y - X.speed 0 := by
  have h := gain_slope X hx hxy
  have k := (Speed.speed_gain X (hx.trans_le hxy)).le
  have hy := hx.trans_le hxy
  refine le_of_mul_le_mul_right (h.trans ?_) hy
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left hxy (sub_nonneg.2 k)

variable {X}

lemma IsScale.scale_pos {s A : ℝ} (h : IsScale X s A) : 0 < A := one_pos.trans_le h.1

/-- The scale does not decrease with the age. -/
lemma IsScale.age_mono {r s A B : ℝ} (hr : 0 < r) (hrs : r ≤ s) (hA : IsScale X r A)
    (hB : IsScale X s B) : A ≤ B := by
  by_contra h
  have hBA : B < A := not_le.1 h
  have k := gain_mono X (one_div_pos.2 hA.scale_pos) (one_div_le_one_div_of_le hB.scale_pos hBA.le)
  have k0 := (Speed.speed_gain X (one_div_pos.2 hB.scale_pos)).le
  have : A ≤ B := by
    rw [← hA.2, ← hB.2]
    exact mul_le_mul hrs k (sub_nonneg.2 (Speed.speed_gain X (one_div_pos.2 hA.scale_pos)).le)
      (hr.le.trans hrs)
  exact h this

lemma IsScale.unique {s A B : ℝ} (hs : 0 < s) (hA : IsScale X s A) (hB : IsScale X s B) :
    A = B :=
  le_antisymm (hA.age_mono hs le_rfl hB) (hB.age_mono hs le_rfl hA)

/-- The upper half of E:mix-14: the scale grows at most like the root of the age. -/
lemma IsScale.ratio_le {r s A B : ℝ} (hr : 0 < r) (hrs : r ≤ s) (hA : IsScale X r A)
    (hB : IsScale X s B) : B / A ≤ Real.sqrt (s / r) := by
  have A0 := hA.scale_pos
  have B0 := hB.scale_pos
  have s0 := hr.trans_le hrs
  have k := gain_slope X (one_div_pos.2 B0) (one_div_le_one_div_of_le A0 (hA.age_mono hr hrs hB))
  have eA : X.speed (1 / A) - X.speed 0 = A / r := by rw [eq_div_iff hr.ne', mul_comm]; exact hA.2
  have eB : X.speed (1 / B) - X.speed 0 = B / s := by rw [eq_div_iff s0.ne', mul_comm]; exact hB.2
  rw [eA, eB] at k
  apply Real.le_sqrt_of_sq_le
  rw [div_pow, div_le_div_iff₀ (pow_pos A0 2) hr]
  have k' : B / s * (1 / A) * (s * A * B * r) ≤ 1 / B * (A / r) * (s * A * B * r) :=
    mul_le_mul_of_nonneg_right k (by positivity)
  have e1 : B / s * (1 / A) * (s * A * B * r) = B ^ 2 * r := by field_simp
  have e2 : 1 / B * (A / r) * (s * A * B * r) = s * A ^ 2 := by field_simp
  rwa [e1, e2] at k'

lemma IsScale.le_sqrt {s A : ℝ} (hs : 0 < s) (h : IsScale X s A) : A ≤ Real.sqrt s := by
  have A0 := h.scale_pos
  have l := (le_abs_self _).trans (Speed.speedLipschitz _ X (1 / A) 0)
  rw [sub_zero, abs_of_pos (one_div_pos.2 A0)] at l
  apply Real.le_sqrt_of_sq_le
  have : A ≤ s * (1 / A) := by
    conv_lhs => rw [← h.2]
    exact mul_le_mul_of_nonneg_left l hs.le
  rw [mul_one_div, le_div_iff₀ A0] at this
  rwa [sq]

variable (X)

/-- The scale exists as soon as s K(1) ≥ 1. -/
lemma scale_of_gain {s : ℝ} (hs : 0 < s) (h : 1 ≤ s * (X.speed 1 - X.speed 0)) :
    ∃ A : ℝ, IsScale X s A := by
  have h₁ : 1 / s ≤ X.speed 1 - X.speed 0 := by rwa [div_le_iff₀ hs, mul_comm]
  have hf : ContinuousOn (fun l => l * (X.speed l - X.speed 0)) (Icc 0 1) :=
    (continuous_id.mul ((Speed.speed_cont X).sub continuous_const)).continuousOn
  obtain ⟨l, hl, he⟩ := intermediate_value_Icc zero_le_one hf
    (show 1 / s ∈ Icc _ _ from ⟨by simpa using hs.le, by simpa using h₁⟩)
  have he' : l * (X.speed l - X.speed 0) = 1 / s := he
  have hl0 : 0 < l := hl.1.lt_of_ne fun h => by
    rw [← h, zero_mul] at he'
    exact (one_div_pos.2 hs).ne he'
  refine ⟨1 / l, (one_le_div hl0).2 hl.2, ?_⟩
  rw [one_div_one_div, eq_div_iff hl0.ne']
  calc s * (X.speed l - X.speed 0) * l = s * (l * (X.speed l - X.speed 0)) := by ring
    _ = 1 := by rw [he', mul_one_div_cancel hs.ne']

end OneDiagram

/-- **E:mix-2 with common constants.** The exponent is 1/(q+1), with q the exponent of the gap. -/
theorem scaleSupply.{v} : ScaleSupply.{v} := by
  rintro ⟨cap, ξ, q, c, C, hcap, hcap1, -, hq, hc, -, hgap⟩
  have hq1 : 0 < q + 1 := by linarith
  have hp : 0 < cap ^ q := Real.rpow_pos_of_pos hcap q
  refine ⟨c ^ (q + 1)⁻¹, (q + 1)⁻¹, max 1 (1 / (c * cap ^ q * cap)), by positivity,
    inv_pos.2 hq1, le_max_left _ _, fun S _ X s hs => ?_⟩
  have s0 : 0 < s := one_pos.trans_le ((le_max_left _ _).trans hs)
  have gap : ∀ b : ℝ, 0 < b → b ≤ cap → c * b ^ q ≤ X.speed b - X.speed 0 := fun b hb hb' => by
    simpa only [abs_of_pos hb] using (hgap S X).2 b (by rwa [abs_of_pos hb])
  have big : 1 / cap ≤ s * (c * cap ^ q) := by
    have := (div_le_iff₀ (by positivity)).1 ((le_max_right _ _).trans hs)
    rw [div_le_iff₀ hcap]
    linarith
  have one : 1 ≤ 1 / cap := (one_le_div hcap).2 hcap1
  have ex : ∃ A : ℝ, IsScale X s A := by
    refine scale_of_gain X s0 ((one.trans big).trans ?_)
    exact mul_le_mul_of_nonneg_left ((gap cap hcap le_rfl).trans (gain_mono X hcap hcap1)) s0.le
  refine ⟨?_, fun A h => ⟨?_, h.le_sqrt s0⟩⟩
  · obtain ⟨A, hA⟩ := ex
    exact ⟨A, hA, fun B hB => hB.unique s0 hA⟩
  have A0 := h.scale_pos
  have small : 1 / A ≤ cap := by
    by_contra hn
    have k := (gap cap hcap le_rfl).trans (gain_mono X hcap (not_le.1 hn).le)
    have : 1 / cap ≤ A := by
      rw [← h.2]
      exact big.trans (mul_le_mul_of_nonneg_left k s0.le)
    exact hn ((one_div_le hcap A0).1 this)
  have k := gap (1 / A) (one_div_pos.2 A0) small
  rw [Real.div_rpow zero_le_one A0.le, Real.one_rpow] at k
  have low : c * s ≤ A ^ (q + 1) := by
    have k' : s * (c * (1 / A ^ q)) ≤ A := by
      conv_rhs => rw [← h.2]
      exact mul_le_mul_of_nonneg_left k s0.le
    have e : s * (c * (1 / A ^ q)) = c * s / A ^ q := by ring
    rw [e, div_le_iff₀ (Real.rpow_pos_of_pos A0 q)] at k'
    rw [Real.rpow_add_one A0.ne']
    linarith
  calc c ^ (q + 1)⁻¹ * s ^ (q + 1)⁻¹ = (c * s) ^ (q + 1)⁻¹ := (Real.mul_rpow hc.le s0.le).symm
    _ ≤ (A ^ (q + 1)) ^ (q + 1)⁻¹ :=
      Real.rpow_le_rpow (by positivity) low (inv_pos.2 hq1).le
    _ = A := Real.rpow_rpow_inv A0.le hq1.ne'

/-- The scale is as large as wanted from an age that does not depend on the fraction. -/
theorem scale_beyond.{v} (h : UniformScale.{v}) (x : ℝ) : ∃ s₀ : ℝ, 1 ≤ s₀ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (s A : ℝ), s₀ ≤ s → IsScale X s A →
      x ≤ A := by
  obtain ⟨c, q, s₀, hc, hq, h1, h⟩ := h
  obtain ⟨s₁, hs₁⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_atTop hq).eventually_ge_atTop (x / c))
  refine ⟨max s₀ s₁, h1.trans (le_max_left _ _), fun S _ X s A hs hA => ?_⟩
  have := (div_le_iff₀ hc).1 (hs₁ s ((le_max_right _ _).trans hs))
  exact (by linarith : x ≤ c * s ^ q).trans ((h S X s ((le_max_left _ _).trans hs)).2 A hA).1

end TetrominoDeposition.Mix
