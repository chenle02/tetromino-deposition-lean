/-
Le Chen. T:fixed-comparison, the last sentence: a function comparable with the square of the
scale B has order t^(2/3) exactly when the speed gain has order x^2 at zero. No probability
here. Book, Chapters 1 and 15.
-/
module

public import TetrominoDeposition.Cell.PhysicalScaleCommon

@[expose] public section
noncomputable section

open Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Cell.FixedComparison

open Shells.Variables PhysicalScale

/-- The equation of the scale has one positive solution. -/
lemma scale_unique {v : ℝ → ℝ} (hv : ConvexOn ℝ univ v) (hg : StrictSpeedGain v)
    {t b d : ℝ} (ht : 0 < t) (hb : 0 < b) (hd : 0 < d)
    (eb : t * kappa v (1 / b) = b) (ed : t * kappa v (1 / d) = d) : b = d := by
  have key {y : ℝ} (hy : 0 < y) (e : t * kappa v (1 / y) = y) : invArg v t = 1 / y := by
    refine invArg_eq_of_spec hv hg (one_div_pos.2 hy) ?_
    have hk : kappa v (1 / y) = y / t := by rw [eq_div_iff ht.ne', mul_comm]; exact e
    rw [hk]
    field_simp
  simpa only [one_div, inv_inj] using (key hb eb).symm.trans (key hd ed)

lemma third_sq {t : ℝ} (ht : 0 ≤ t) : (t ^ (1 / 3 : ℝ)) ^ 2 = t ^ (2 / 3 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht]
  norm_num

lemma third_cube {t : ℝ} (ht : 0 ≤ t) : (t ^ (1 / 3 : ℝ)) ^ 3 = t := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht]
  norm_num

/-- From squares to cubes, for nonnegative numbers. -/
lemma cube_le {p x y : ℝ} (hp : 0 ≤ p) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : p * x ^ 2 ≤ y ^ 2) :
    √p ^ 3 * x ^ 3 ≤ y ^ 3 := by
  have h1 : √p * x ≤ y := by
    refine (pow_le_pow_iff_left₀ (by positivity) hy two_ne_zero).1 ?_
    rwa [mul_pow, Real.sq_sqrt hp]
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h1 3

lemma le_cube {p x y : ℝ} (hp : 0 ≤ p) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : y ^ 2 ≤ p * x ^ 2) :
    y ^ 3 ≤ √p ^ 3 * x ^ 3 := by
  have h1 : y ≤ √p * x := by
    refine (pow_le_pow_iff_left₀ hy (by positivity) two_ne_zero).1 ?_
    rwa [mul_pow, Real.sq_sqrt hp]
  rw [← mul_pow]
  exact pow_le_pow_left₀ hy h1 3

variable {v B : ℝ → ℝ} {V : ℝ≥0 → ℝ} {c C t₀ : ℝ}

/-- From the order of V to the order of the speed gain. Every small x > 0 is 1/B(t) at the time
t = 1/(x κ x). -/
lemma gain_of_order (hv : ConvexOn ℝ univ v) (hk : Continuous (kappa v))
    (hg : StrictSpeedGain v) (hB : PhysicalScaleProps v B) (hc : 0 < c) (hC : 0 < C)
    (ht₀ : 0 < t₀)
    (h : ∀ t : ℝ≥0, t₀ ≤ (t : ℝ) → c ^ 2 * B t ^ 2 ≤ V t ∧ V t ≤ C ^ 2 * B t ^ 2)
    (ho : ∃ k K : ℝ, 0 < k ∧ 0 < K ∧ ∀ᶠ t : ℝ≥0 in atTop,
      k * (t : ℝ) ^ (2 / 3 : ℝ) ≤ V t ∧ V t ≤ K * (t : ℝ) ^ (2 / 3 : ℝ)) :
    ∃ k K : ℝ, 0 < k ∧ 0 < K ∧ ∀ᶠ x : ℝ in 𝓝[>] 0,
      k * x ^ 2 ≤ kappa v x ∧ kappa v x ≤ K * x ^ 2 := by
  obtain ⟨k, K, hk0, hK0, he⟩ := ho
  obtain ⟨T, hT⟩ := eventually_atTop.1 he
  have hA : 0 < max (T : ℝ) t₀ := lt_max_of_lt_right ht₀
  refine ⟨√(k / C ^ 2) ^ 3, √(K / c ^ 2) ^ 3, by positivity, by positivity, ?_⟩
  have hz := (scaleProd_tendsto_zero hk).eventually (Iio_mem_nhds (one_div_pos.2 hA))
  filter_upwards [hz, self_mem_nhdsWithin] with x hx hx0
  have hx0 : 0 < x := hx0
  have hx : x * kappa v x < 1 / max (T : ℝ) t₀ := hx
  have hκ : 0 < kappa v x := hg x hx0
  have hp : 0 < x * kappa v x := mul_pos hx0 hκ
  obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, (t : ℝ) = 1 / (x * kappa v x) := ⟨⟨_, (one_div_pos.2 hp).le⟩, rfl⟩
  have htp : 0 < (t : ℝ) := ht ▸ one_div_pos.2 hp
  have hAt : max (T : ℝ) t₀ < t := by
    rw [ht]
    exact (lt_one_div hp hA).1 hx
  have hb : B t = 1 / x := by
    refine scale_unique hv hg htp (hB.1 _ htp) (one_div_pos.2 hx0) (hB.2.2.2.2.1 _ htp) ?_
    rw [one_div_one_div, ht]
    field_simp
  obtain ⟨o₁, o₂⟩ := hT t (NNReal.coe_le_coe.1 ((le_max_left _ _).trans hAt.le))
  obtain ⟨b₁, b₂⟩ := h t ((le_max_right _ _).trans hAt.le)
  rw [← third_sq htp.le] at o₁ o₂
  rw [hb] at b₁ b₂
  have hτ : 0 ≤ (t : ℝ) ^ (1 / 3 : ℝ) := by positivity
  have lo := cube_le (p := k / C ^ 2) (by positivity) hτ (one_div_pos.2 hx0).le (by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm _ (C ^ 2)]
    exact o₁.trans b₂)
  have hi := le_cube (p := K / c ^ 2) (by positivity) hτ (one_div_pos.2 hx0).le (by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm _ (c ^ 2)]
    exact b₁.trans o₂)
  rw [third_cube htp.le, ht, mul_one_div] at lo hi
  rw [one_div_pow] at lo hi
  constructor
  · rw [div_le_div_iff₀ hp (by positivity), one_mul] at lo
    exact le_of_mul_le_mul_left (by linarith) hx0
  · rw [div_le_div_iff₀ (by positivity) hp, one_mul] at hi
    exact le_of_mul_le_mul_left (by linarith) hx0

/-- From the order of the speed gain to the order of V. -/
lemma order_of_gain (hB : PhysicalScaleProps v B) (hc : 0 < c) (hC : 0 < C)
    (h : ∀ t : ℝ≥0, t₀ ≤ (t : ℝ) → c ^ 2 * B t ^ 2 ≤ V t ∧ V t ≤ C ^ 2 * B t ^ 2)
    (ho : ∃ k K : ℝ, 0 < k ∧ 0 < K ∧ ∀ᶠ x : ℝ in 𝓝[>] 0,
      k * x ^ 2 ≤ kappa v x ∧ kappa v x ≤ K * x ^ 2) :
    ∃ k K : ℝ, 0 < k ∧ 0 < K ∧ ∀ᶠ t : ℝ≥0 in atTop,
      k * (t : ℝ) ^ (2 / 3 : ℝ) ≤ V t ∧ V t ≤ K * (t : ℝ) ^ (2 / 3 : ℝ) := by
  obtain ⟨k, K, hk0, hK0, he⟩ := ho
  have hcoe : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.2 tendsto_id
  have hlim : Tendsto (fun t : ℝ≥0 => (B t)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp (hB.2.2.2.1.comp hcoe)
  refine ⟨c ^ 2 * (k ^ (1 / 3 : ℝ)) ^ 2, C ^ 2 * (K ^ (1 / 3 : ℝ)) ^ 2, by positivity,
    by positivity, ?_⟩
  filter_upwards [hlim.eventually he, hcoe.eventually_ge_atTop t₀,
    hcoe.eventually_gt_atTop 0] with t g ht htp
  obtain ⟨b₁, b₂⟩ := h t ht
  have hb := hB.1 _ htp
  have e := hB.2.2.2.2.1 _ htp
  have ek : kappa v (B t)⁻¹ = B t / t := by
    rw [eq_div_iff htp.ne', mul_comm, ← one_div]
    exact e
  rw [ek, inv_pow, ← div_eq_mul_inv, ← div_eq_mul_inv] at g
  obtain ⟨g₁, g₂⟩ := g
  rw [div_le_div_iff₀ (by positivity) htp] at g₁
  rw [div_le_div_iff₀ htp (by positivity)] at g₂
  rw [← third_sq htp.le]
  have hτ : 0 ≤ (t : ℝ) ^ (1 / 3 : ℝ) := by positivity
  have lo : k ^ (1 / 3 : ℝ) * (t : ℝ) ^ (1 / 3 : ℝ) ≤ B t := by
    refine (pow_le_pow_iff_left₀ (by positivity) hb.le three_ne_zero).1 ?_
    rw [mul_pow, third_cube hk0.le, third_cube htp.le]
    linarith
  have hi : B t ≤ K ^ (1 / 3 : ℝ) * (t : ℝ) ^ (1 / 3 : ℝ) := by
    refine (pow_le_pow_iff_left₀ hb.le (by positivity) three_ne_zero).1 ?_
    rw [mul_pow, third_cube hK0.le, third_cube htp.le]
    linarith
  constructor
  · refine le_trans ?_ b₁
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) lo 2
  · refine b₂.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← mul_pow]
    exact pow_le_pow_left₀ hb.le hi 2

end TetrominoDeposition.Cell.FixedComparison
