/- Le Chen. Modulus of continuity in probability. The mesh count adapts StationaryProfile.lean.
We use an exponential crossing bound instead of moments and choose the mesh d as the
reciprocal square. -/
module

public import TetrominoDeposition.Goe.GeoWalk.Curve

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology

namespace TetrominoDeposition.Goe.Geo.Tilt
open Scaling Gaussian

lemma steady (p : ℝ) (k : ℕ) (e : ℝ) (he : 0 < e) (η : ℝ≥0∞) (hη : 0 < η) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ n in atTop, law p {ω | ¬ SteadyOn k d e (curve n ω)} ≤ η := by
  have hlim : Tendsto (fun x : ℝ => ENNReal.ofReal
      ((2 * k + 7) * x^2 * (2 * exp (80 - (e/8)*x)))) atTop (𝓝 0) := by
    have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (e/8) (by positivity)).const_mul
      ((2*k + 7) * 2 * exp 80)
    rw [mul_zero] at ht
    rw [← ENNReal.ofReal_zero]
    apply ENNReal.tendsto_ofReal
    refine ht.congr fun x => ?_
    rw [show (2:ℝ) = (↑(2:ℕ) : ℝ) by norm_num, Real.rpow_natCast, sub_eq_add_neg,
      exp_add, neg_mul]
    push_cast
    ring
  have htop : Tendsto (fun x : ℝ => e*x^2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).const_mul_atTop he
  obtain ⟨t,ht,htp,hsmall⟩ := ((eventually_ge_atTop 1).and
    ((htop.eventually (eventually_ge_atTop (32*|p|))).and
      (hlim.eventually (ge_mem_nhds hη)))).exists
  have ht0 : 0 < t := by linarith
  let d := 1/t^2
  have hd : 0 < d := by unfold d; positivity
  have hd1 : d ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
  refine ⟨d, hd, ?_⟩
  filter_upwards [eventually_gt_atTop 0, neighborhood p,
    height_top.eventually (eventually_ge_atTop (40*t)),
    width_top.eventually (eventually_ge_atTop (2/d))] with n hn hne hw hsd
  have hr0 := height_pos hn
  set s := width n
  have hs0 := width_pos hn
  rw [div_le_iff₀ hd] at hsd
  have hs : 1 ≤ s := by nlinarith
  let L : ℕ := ⌈s * d⌉₊ + 1
  let Q : ℕ := ⌈((k : ℝ) + 1) / d⌉₊
  have L1 : s * d + 1 ≤ L := by
    simp only [L]; push_cast; linarith [Nat.le_ceil (s * d)]
  have L2 : (L : ℝ) ≤ 2 * (s * d) := by
    have := Nat.ceil_lt_add_one (a := s * d) (by positivity)
    simp only [L]; push_cast; linarith
  have Q1 : ((k : ℝ) + 1) / d ≤ Q := Nat.le_ceil _
  have Q2 : (2 * (Q : ℝ) + 1) * d ≤ 2 * k + 7 := by
    have := Nat.ceil_lt_add_one (a := ((k : ℝ) + 1) / d) (by positivity)
    have h' : (Q : ℝ) * d ≤ (((k : ℝ) + 1) / d + 1) * d :=
      mul_le_mul_of_nonneg_right this.le hd.le
    rw [add_mul, div_mul_cancel₀ _ hd.ne'] at h'
    nlinarith
  have hQ : s * k + 1 ≤ L * Q := by
    rw [div_le_iff₀ hd] at Q1
    have a : s * d * Q ≤ L * Q := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    nlinarith
  let A := Finset.Icc (-(Q : ℤ)) Q
  let E := fun q : ℤ => {ω | ¬ oscillation (2*L) (q*L) (third n ω) < e * (height n / 3) / 2}
  have sub : {ω | ¬ SteadyOn k d e (curve n ω)} ⊆ ⋃ q ∈ A, E q := by
    intro ω h
    by_contra hc
    simp only [E, mem_iUnion, not_exists, mem_ofPred_eq, not_not] at hc
    exact h (steady_of_blocks (show 0 < L by unfold L; omega) (width_eq hn)
      (height_eq hn) hs (by positivity) L1 hQ hc)
  have each (q : ℤ) : law p (E q) ≤ ENNReal.ofReal (2 * exp (80 - (e/8)*t)) :=
    block_tail hn hne he ht0 htp hw L2 _
  refine (measure_mono sub).trans ((measure_biUnion_finset_le A E).trans
    ((Finset.sum_le_sum fun q _ => each q).trans (le_trans ?_ hsmall)))
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have card : (A.card : ℝ) = 2 * Q + 1 := by
    unfold A
    rw [Int.card_Icc]
    have : ((Q : ℤ) + 1 - -(Q : ℤ)).toNat = 2 * Q + 1 := by omega
    rw [this]; push_cast; ring
  rw [card]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  unfold d at Q2
  field_simp at Q2
  linarith

end TetrominoDeposition.Goe.Geo.Tilt
