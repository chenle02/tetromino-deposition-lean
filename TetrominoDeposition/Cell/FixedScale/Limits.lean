/-
Le Chen. T:fixed-scale, the real analysis: two quantities within constant factors have a
bounded log ratio, and a quantity of order g^p has log exponent p against g. No probability
here. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PhysicalScaleCommon

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology

namespace TetrominoDeposition.Cell.FixedScale

lemma log_between {c C f g : ℝ} (hc : 0 < c) (hg : 0 < g) (h₁ : c * g ≤ f) (h₂ : f ≤ C * g) :
    |Real.log (f / g)| ≤ |Real.log c| + |Real.log C| := by
  have a₁ : c ≤ f / g := (le_div_iff₀ hg).2 h₁
  have a₂ : f / g ≤ C := (div_le_iff₀ hg).2 h₂
  have l₁ := Real.log_le_log hc a₁
  have l₂ := Real.log_le_log (hc.trans_le a₁) a₂
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (Real.log c), abs_nonneg (Real.log C)]
  · linarith [le_abs_self (Real.log C), abs_nonneg (Real.log c)]

/-- A constant is below ε log t from an explicit time on. -/
lemma log_late {m ε t : ℝ} (hε : 0 < ε) (ht : Real.exp (m / ε) ≤ t) : m ≤ ε * Real.log t :=
  (div_le_iff₀' hε).1 ((Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le ht)).2 ht)

/-- A quantity of order g^p has log exponent p against g. -/
lemma log_ratio {ι : Type*} {l : Filter ι} {f g : ι → ℝ} {c C p : ℝ} (hc : 0 < c)
    (hg : Tendsto g l atTop) (h : ∀ᶠ i in l, c * g i ^ p ≤ f i ∧ f i ≤ C * g i ^ p) :
    Tendsto (fun i => Real.log (f i) / Real.log (g i)) l (𝓝 p) := by
  have h0 : Tendsto (fun i => (Real.log (f i) - p * Real.log (g i)) / Real.log (g i)) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      ((Real.tendsto_log_atTop.comp hg).const_div_atTop (|Real.log c| + |Real.log C|))
    filter_upwards [h, hg.eventually_gt_atTop 1] with i hi h1
    have g0 : 0 < g i := by linarith
    have gp : 0 < g i ^ p := Real.rpow_pos_of_pos g0 p
    have b := log_between hc gp hi.1 hi.2
    have f0 : 0 < f i := (mul_pos hc gp).trans_le hi.1
    rw [Real.log_div f0.ne' gp.ne', Real.log_rpow g0] at b
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.log_pos h1)]
    exact div_le_div_of_nonneg_right b (Real.log_pos h1).le
  have h1 := h0.add_const p
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [hg.eventually_gt_atTop 1] with i hi
  have := (Real.log_pos hi).ne'
  field_simp
  ring

/-- A speed gain of order x² has exponent 2 at zero. -/
lemma gain_exponent {f : ℝ → ℝ} {k K : ℝ} (hk : 0 < k)
    (h : ∀ᶠ x : ℝ in 𝓝[>] 0, k * x ^ 2 ≤ f x ∧ f x ≤ K * x ^ 2) :
    Tendsto (fun x => Real.log (f x) / Real.log x) (𝓝[>] 0) (𝓝 2) := by
  have h1 : ∀ᶠ x : ℝ in 𝓝[>] 0, k * x⁻¹ ^ (-2 : ℝ) ≤ f x ∧ f x ≤ K * x⁻¹ ^ (-2 : ℝ) := by
    filter_upwards [h, self_mem_nhdsWithin] with x hx h0
    have h0 : 0 < x := h0
    rwa [Real.inv_rpow h0.le, Real.rpow_neg h0.le, inv_inv, Real.rpow_two]
  have h2 := (log_ratio hk tendsto_inv_nhdsGT_zero h1).neg
  rw [neg_neg] at h2
  refine h2.congr fun x => ?_
  rw [Real.log_inv, div_neg, neg_neg]

/-- A real limit is the lower and the upper limit in the extended reals. -/
lemma both_limits {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → ℝ} {a : ℝ}
    (h : Tendsto f l (𝓝 a)) :
    liminf (fun i => ((f i : ℝ) : EReal)) l = a ∧ limsup (fun i => ((f i : ℝ) : EReal)) l = a := by
  have h1 : Tendsto (fun i => ((f i : ℝ) : EReal)) l (𝓝 (a : EReal)) :=
    (continuous_coe_real_ereal.tendsto a).comp h
  exact ⟨h1.liminf_eq, h1.limsup_eq⟩

/-- The rate of T:mix-order at a fixed fraction a > 0, for t ≥ 1. -/
lemma rate_order {a t : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (ht : 1 ≤ t) :
    (2 : ℝ) ^ (-(1 / 3) : ℝ) * t ^ (2 / 3 : ℝ) ≤ t * (1 + a * t) ^ (-(1 / 3) : ℝ) ∧
      t * (1 + a * t) ^ (-(1 / 3) : ℝ) ≤ a ^ (-(1 / 3) : ℝ) * t ^ (2 / 3 : ℝ) := by
  have t0 : 0 < t := by linarith
  have e : t ^ (2 / 3 : ℝ) = t * t ^ (-(1 / 3) : ℝ) := by
    rw [← Real.rpow_one_add' t0.le (by norm_num)]
    norm_num
  have l₁ := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1 + a * t)
    (by nlinarith : 1 + a * t ≤ 2 * t) (by norm_num : (-(1 / 3) : ℝ) ≤ 0)
  have l₂ := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < a * t)
    (by linarith : a * t ≤ 1 + a * t) (by norm_num : (-(1 / 3) : ℝ) ≤ 0)
  rw [Real.mul_rpow (by norm_num) t0.le] at l₁
  rw [Real.mul_rpow ha.le t0.le] at l₂
  rw [e, mul_left_comm, mul_left_comm (a ^ _)]
  exact ⟨mul_le_mul_of_nonneg_left l₁ t0.le, mul_le_mul_of_nonneg_left l₂ t0.le⟩

/-- Changing the scale b to the root of a quantity of order b² costs constant factors. -/
lemma min_root {a b c C V : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hC : 0 ≤ C)
    (h₁ : c * b ^ 2 ≤ V) (h₂ : V ≤ C * b ^ 2) :
    min 1 √c * min a b ≤ min a √V ∧ min a √V ≤ max 1 √C * min a b := by
  have r₁ : √c * b ≤ √V := by
    have := Real.sqrt_le_sqrt h₁
    rwa [Real.sqrt_mul hc, Real.sqrt_sq hb] at this
  have r₂ : √V ≤ √C * b := by
    have := Real.sqrt_le_sqrt h₂
    rwa [Real.sqrt_mul hC, Real.sqrt_sq hb] at this
  have m0 : 0 ≤ min a b := le_min ha hb
  refine ⟨le_min ?_ ?_, ?_⟩
  · simpa only [one_mul] using mul_le_mul (min_le_left 1 √c) (min_le_left a b) m0 zero_le_one
  · exact (mul_le_mul (min_le_right 1 √c) (min_le_right a b) m0 (Real.sqrt_nonneg c)).trans r₁
  · rcases le_total a b with h | h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (le_mul_of_one_le_left ha (le_max_left _ _))
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans
        (r₂.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hb))

end TetrominoDeposition.Cell.FixedScale
