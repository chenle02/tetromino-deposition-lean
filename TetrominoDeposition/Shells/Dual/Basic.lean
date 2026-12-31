/-
Le Chen. The deterministic dual: facts about κ and the scales. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Dual.Lemmas
public import Mathlib.Analysis.Convex.Continuous

@[expose] public section
noncomputable section

open Set Filter Topology

namespace TetrominoDeposition.Shells.Dual

open Variables (Scales kappa)

variable {S : Scales} {v : ℝ → ℝ}

lemma kappa_zero (v : ℝ → ℝ) : kappa v 0 = 0 := by simp [kappa]

lemma u_eq (S : Scales) (t : ℝ) : S.u t = S.B t ^ 2 / t := rfl

lemma W_eq (S : Scales) (t : ℝ) : S.W t = S.B t ^ 2 := rfl

namespace Standing

variable (h : Standing S v)
include h

/-! ### κ is even, convex, nonnegative, monotone in |p| -/

lemma kappa_neg (p : ℝ) : kappa v (-p) = kappa v p := by
  simp [kappa, h.even p]

lemma kappa_convex : ConvexOn ℝ univ (kappa v) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have := h.convex.2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [kappa, smul_eq_mul] at this ⊢
  have e : a * (v x - v 0) + b * (v y - v 0) = a * v x + b * v y - v 0 := by
    linear_combination (-(v 0)) * hab
  rw [e]; linarith

lemma kappa_continuous : Continuous (kappa v) :=
  continuousOn_univ.mp (ConvexOn.continuousOn isOpen_univ h.kappa_convex)

/-- κ(s p) ≤ s κ(p) for 0 ≤ s ≤ 1, from κ(0) = 0. -/
lemma kappa_mul_le {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (p : ℝ) :
    kappa v (s * p) ≤ s * kappa v p := by
  have := h.kappa_convex.2 (mem_univ p) (mem_univ 0) hs (by linarith : 0 ≤ 1 - s)
    (by ring)
  simpa [kappa_zero v, smul_eq_mul] using this

lemma kappa_nonneg (p : ℝ) : 0 ≤ kappa v p := by
  have h3 := h.kappa_convex.2 (mem_univ p) (mem_univ (-p))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at h3
  have e : (1/2:ℝ) * p + 1/2 * -p = 0 := by ring
  rw [e, kappa_zero v, h.kappa_neg] at h3
  linarith

lemma kappa_abs (p : ℝ) : kappa v |p| = kappa v p := by
  rcases abs_choice p with hq | hq <;> rw [hq]; exact h.kappa_neg p

lemma kappa_abs_le {p p' : ℝ} (hp : |p| ≤ |p'|) : kappa v p ≤ kappa v p' := by
  rw [← h.kappa_abs p, ← h.kappa_abs p']
  rcases eq_or_ne p' 0 with h0 | h0
  · have : |p| = 0 := le_antisymm (by simpa [h0] using hp) (abs_nonneg p)
    simp [this, h0]
  have hpos : 0 < |p'| := abs_pos.mpr h0
  have hs1 : |p| / |p'| ≤ 1 := div_le_one_of_le₀ hp hpos.le
  have h1 := h.kappa_mul_le (div_nonneg (abs_nonneg p) hpos.le) hs1 |p'|
  rw [div_mul_cancel₀ _ hpos.ne'] at h1
  exact h1.trans (mul_le_of_le_one_left (h.kappa_nonneg _) hs1)

/-! ### The scales -/

lemma t₀_pos : 0 < S.t₀ := by linarith [h.physical.t₀_ge]
lemma a_pos : 0 < S.a := h.physical.a_pos
lemma b_pos : 0 < S.b := h.physical.a_pos.trans h.physical.ab
lemma b_lt : S.b < 1/2 := h.physical.b_lt
lemma R_pos : 0 < S.R := by linarith [h.physical.R_ge]
lemma B_pos {t : ℝ} (ht : 0 < t) : 0 < S.B t := h.physical.pos t ht

lemma B_mono {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : S.B s ≤ S.B t :=
  h.physical.mono (mem_Ioi.mpr hs) (mem_Ioi.mpr (hs.trans_le hst)) hst

lemma kappa_inv {t : ℝ} (ht : 0 < t) : kappa v (1 / S.B t) = S.B t / t := by
  have := h.physical.inverse t ht
  field_simp; linarith [this]

omit h in
lemma W_eq_mul {t : ℝ} (ht : 0 < t) : S.W t = t * S.u t := by
  rw [W_eq, u_eq]; field_simp

lemma u_pos {t : ℝ} (ht : 0 < t) : 0 < S.u t := by
  rw [u_eq]; exact div_pos (pow_pos (h.B_pos ht) 2) ht

/-- u is nonincreasing at large scales, by the square-root ratio. -/
lemma u_anti {s t : ℝ} (hs : S.t₀ ≤ s) (hst : s ≤ t) : S.u t ≤ S.u s := by
  have hs0 : 0 < s := h.t₀_pos.trans_le hs
  have ht0 : 0 < t := hs0.trans_le hst
  have hr := (h.physical.ratios s t hs hst).2.2
  have hBs := h.B_pos hs0
  have hBt := h.B_pos ht0
  have h1 : S.B t ≤ S.B s * Real.sqrt (t / s) := by
    rwa [div_le_iff₀ hBs, mul_comm] at hr
  have h2 : S.B t ^ 2 ≤ S.B s ^ 2 * (t / s) := by
    have := pow_le_pow_left₀ hBt.le h1 2
    rwa [mul_pow, Real.sq_sqrt (div_nonneg ht0.le hs0.le)] at this
  rw [u_eq, u_eq, div_le_div_iff₀ ht0 hs0]
  have : S.B s ^ 2 * (t / s) * s = S.B s ^ 2 * t := by field_simp
  nlinarith

lemma u_continuousOn : ContinuousOn S.u (Ioi 0) := by
  intro t ht
  have hB := h.physical.continuous t ht
  exact ((hB.pow 2).div continuousWithinAt_id (ne_of_gt ht))

lemma u_tendsto : Tendsto S.u atTop (𝓝 0) := by
  have ht₀ := h.t₀_pos
  set c := S.R ^ 2 * S.u S.t₀
  have hlim : Tendsto (fun t => c * (t / S.t₀) ^ (-(1 - 2 * S.b))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => t / S.t₀) atTop atTop :=
      tendsto_id.atTop_div_const ht₀
    have h2 := (tendsto_rpow_neg_atTop (by linarith [h.b_lt] : 0 < 1 - 2 * S.b)).comp h1
    simpa using h2.const_mul c
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · filter_upwards [eventually_gt_atTop 0] with t ht using (h.u_pos ht).le
  · filter_upwards [eventually_ge_atTop S.t₀] with t ht
    have ht0 : 0 < t := ht₀.trans_le ht
    have hr := (h.physical.ratios S.t₀ t le_rfl ht).2.1
    have hB0 := h.B_pos ht₀
    have hBt := h.B_pos ht0
    have hq : 0 < t / S.t₀ := div_pos ht0 ht₀
    have h1 : S.B t ≤ S.R * (t / S.t₀) ^ S.b * S.B S.t₀ := by
      rwa [div_le_iff₀ hB0] at hr
    have h2 : S.B t ^ 2 ≤ S.R ^ 2 * (t / S.t₀) ^ (2 * S.b) * S.B S.t₀ ^ 2 := by
      have := pow_le_pow_left₀ hBt.le h1 2
      have e : (S.R * (t / S.t₀) ^ S.b * S.B S.t₀) ^ 2
          = S.R ^ 2 * (t / S.t₀) ^ (2 * S.b) * S.B S.t₀ ^ 2 := by
        rw [mul_pow, mul_pow, ← Real.rpow_natCast ((t / S.t₀) ^ S.b) 2,
          ← Real.rpow_mul hq.le]
        ring_nf
      linarith [e ▸ this]
    have e2 : (t / S.t₀) ^ (-(1 - 2 * S.b)) = (t / S.t₀) ^ (2 * S.b) / (t / S.t₀) := by
      rw [show -(1 - 2 * S.b) = 2 * S.b - 1 by ring, Real.rpow_sub hq, Real.rpow_one]
    rw [u_eq, e2]
    simp only [c, u_eq]
    rw [div_le_iff₀ ht0]
    have : S.R ^ 2 * (S.B S.t₀ ^ 2 / S.t₀) * ((t / S.t₀) ^ (2 * S.b) / (t / S.t₀)) * t
        = S.R ^ 2 * (t / S.t₀) ^ (2 * S.b) * S.B S.t₀ ^ 2 := by
      field_simp
    linarith

/-- Every value of u below u r is taken at a later scale. -/
lemma exists_u_eq {r q : ℝ} (hr : S.t₀ ≤ r) (hq : 0 < q) (hqr : q ≤ S.u r) :
    ∃ r' ≥ r, S.u r' = q := by
  have hr0 : 0 < r := h.t₀_pos.trans_le hr
  obtain ⟨T, hT⟩ := (eventually_atTop.mp
    ((h.u_tendsto.eventually (gt_mem_nhds hq)).and (eventually_ge_atTop r)))
  have hTr : r ≤ T := (hT T le_rfl).2
  have hcont : ContinuousOn S.u (Icc r T) :=
    h.u_continuousOn.mono fun x hx => mem_Ioi.mpr (hr0.trans_le hx.1)
  obtain ⟨r', hr', he⟩ := intermediate_value_Icc' hTr hcont
    ⟨(hT T le_rfl).1.le, hqr⟩
  exact ⟨r', hr'.1, he⟩

/-! ### κ at the inverse scales -/

/-- Upper bound, from the upper ratio at the later scale m r. -/
lemma kappa_upper {r m : ℝ} (hr : S.t₀ ≤ r) (hm : 1 ≤ m) :
    kappa v (1 / (S.R * m ^ S.b * S.B r)) ≤ S.R * m ^ S.b * S.B r / (m * r) := by
  have hr0 : 0 < r := h.t₀_pos.trans_le hr
  have hm0 : 0 < m := by linarith
  have hmr : r ≤ m * r := by nlinarith
  have hs0 : 0 < m * r := by positivity
  have hrat := (h.physical.ratios r (m * r) hr hmr).2.1
  have hBr := h.B_pos hr0
  have hBs := h.B_pos hs0
  rw [show m * r / r = m by field_simp, div_le_iff₀ hBr] at hrat
  have hX : 0 < S.R * m ^ S.b * S.B r := by
    have := h.R_pos; positivity
  have h1 : kappa v (1 / (S.R * m ^ S.b * S.B r)) ≤ kappa v (1 / S.B (m * r)) := by
    apply h.kappa_abs_le
    rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
    exact one_div_le_one_div_of_le hBs hrat
  rw [h.kappa_inv hs0] at h1
  calc _ ≤ S.B (m * r) / (m * r) := h1
    _ ≤ _ := div_le_div_of_nonneg_right hrat hs0.le

/-- Lower bound, from the upper ratio at the earlier scale r / m. -/
lemma kappa_lower {r m : ℝ} (hr : S.t₀ ≤ r / m) (hm : 1 ≤ m) :
    S.B r / (S.R * m ^ S.b) * m / r ≤ kappa v (S.R * m ^ S.b / S.B r) := by
  have hm0 : 0 < m := by linarith
  have hs0 : 0 < r / m := h.t₀_pos.trans_le hr
  have hr0 : 0 < r := by
    have := mul_pos hs0 hm0; rwa [div_mul_cancel₀ _ hm0.ne'] at this
  have hsr : r / m ≤ r := div_le_self hr0.le hm
  have hrat := (h.physical.ratios (r / m) r hr hsr).2.1
  have hBr := h.B_pos hr0
  have hBs := h.B_pos hs0
  have hRm : 0 < S.R * m ^ S.b := by have := h.R_pos; positivity
  rw [show r / (r / m) = m by field_simp, div_le_iff₀ hBs] at hrat
  -- hrat : B r ≤ R m^b B (r/m)
  have hB : S.B r / (S.R * m ^ S.b) ≤ S.B (r / m) := by
    rw [div_le_iff₀ hRm]; linarith [mul_comm (S.R * m ^ S.b) (S.B (r / m))]
  have h1 : kappa v (1 / S.B (r / m)) ≤ kappa v (S.R * m ^ S.b / S.B r) := by
    apply h.kappa_abs_le
    rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
    rw [div_le_div_iff₀ hBs hBr, one_mul]
    linarith [mul_comm (S.R * m ^ S.b) (S.B (r / m))]
  rw [h.kappa_inv hs0] at h1
  calc S.B r / (S.R * m ^ S.b) * m / r = S.B r / (S.R * m ^ S.b) / (r / m) := by
        field_simp
    _ ≤ S.B (r / m) / (r / m) := div_le_div_of_nonneg_right hB hs0.le
    _ ≤ _ := h1

/-- Upper bound for E:tt-K, from the lower ratio at the earlier scale r / m. -/
lemma kappa_upper_K {r m : ℝ} (hr : S.t₀ ≤ r / m) (hm : 1 ≤ m) :
    kappa v (m ^ S.a / S.R / S.B r) ≤ S.R * S.B r / m ^ S.a * m / r := by
  have hm0 : 0 < m := by linarith
  have hs0 : 0 < r / m := h.t₀_pos.trans_le hr
  have hr0 : 0 < r := by
    have := mul_pos hs0 hm0; rwa [div_mul_cancel₀ _ hm0.ne'] at this
  have hsr : r / m ≤ r := div_le_self hr0.le hm
  have hrat := (h.physical.ratios (r / m) r hr hsr).1
  have hBr := h.B_pos hr0
  have hBs := h.B_pos hs0
  have hR := h.R_pos
  have hma : 0 < m ^ S.a := by positivity
  rw [show r / (r / m) = m by field_simp, le_div_iff₀ hBs] at hrat
  -- hrat : m^a / R * B (r/m) ≤ B r
  have hB : S.B (r / m) ≤ S.R * S.B r / m ^ S.a := by
    rw [le_div_iff₀ hma]
    have : m ^ S.a / S.R * S.B (r / m) * S.R = S.B (r / m) * m ^ S.a := by
      field_simp
    nlinarith
  have h1 : kappa v (m ^ S.a / S.R / S.B r) ≤ kappa v (1 / S.B (r / m)) := by
    apply h.kappa_abs_le
    rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
    rw [div_le_div_iff₀ hBr hBs, one_mul]
    exact hrat
  rw [h.kappa_inv hs0] at h1
  calc _ ≤ S.B (r / m) / (r / m) := h1
    _ ≤ S.R * S.B r / m ^ S.a / (r / m) := div_le_div_of_nonneg_right hB hs0.le
    _ = _ := by field_simp

end Standing

end TetrominoDeposition.Shells.Dual
