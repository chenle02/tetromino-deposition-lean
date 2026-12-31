/-
Le Chen. For L:goe-stationary: the rescaled profile is a random continuous function, its
values have bounded first moments, and its modulus of continuity is small in probability. The
only input is `Gaussian.ProfileInput`. Book, Chapter 18.
-/
module

public import TetrominoDeposition.Goe.StationaryCriterion
public import TetrominoDeposition.Cell.GaussianTarget
import TetrominoDeposition.Cell.SpatialOscillationSplit

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology ENNReal

namespace TetrominoDeposition.Goe.Scaling

open Graphical Gaussian

/-! ### Interpolation -/

/-- Around a site k the interpolation is one continuous formula. -/
lemma interpolated_two (Y : Profile ℝ) (k : ℤ) {u : ℝ} (h1 : (k : ℝ) - 1 < u)
    (h2 : u < k + 1) : interpolated Y u =
      Y k + max (u - k) 0 * (Y (k + 1) - Y k) + min (u - k) 0 * (Y k - Y (k - 1)) := by
  rcases le_or_gt (k : ℝ) u with h | h
  · have e : ⌊u⌋ = k := Int.floor_eq_iff.2 ⟨h, h2⟩
    rw [interpolated, Int.fract, e, max_eq_left (by linarith), min_eq_right (by linarith)]
    ring
  · have e : ⌊u⌋ = k - 1 := Int.floor_eq_iff.2 (by push_cast; constructor <;> linarith)
    rw [interpolated, Int.fract, e, max_eq_right (by linarith), min_eq_left (by linarith),
      sub_add_cancel]
    push_cast
    ring

lemma interpolated_cont (Y : Profile ℝ) : Continuous (interpolated Y) := by
  refine continuous_iff_continuousAt.2 fun u => ?_
  have h1 := Int.floor_le u
  have h2 := Int.lt_floor_add_one u
  generalize hk : ⌊u⌋ = k at h1 h2
  have hc : Continuous fun u : ℝ => Y k + max (u - k) 0 * (Y (k + 1) - Y k) +
      min (u - k) 0 * (Y k - Y (k - 1)) := by fun_prop
  refine hc.continuousAt.congr ?_
  filter_upwards [Ioo_mem_nhds (show (k : ℝ) - 1 < u by linarith) h2] with w hw
  exact (interpolated_two Y k hw.1 hw.2).symm

/-- The interpolation near a site c is within the oscillation around c. -/
lemma interpolated_osc (Y : Profile ℝ) {u : ℝ} {c : ℤ} {N : ℕ} (h1 : c - N ≤ ⌊u⌋)
    (h2 : ⌊u⌋ + 1 ≤ c + N) : |interpolated Y u - Y c| ≤ oscillation N c Y := by
  have a := Cell.SpatialOscillation.inside Y (x := ⌊u⌋) h1 (by omega)
  have b := Cell.SpatialOscillation.inside Y (x := ⌊u⌋ + 1) (by omega) h2
  have t0 := Int.fract_nonneg u
  have t1 := (Int.fract_lt_one u).le
  have e : interpolated Y u - Y c =
      (1 - Int.fract u) * (Y ⌊u⌋ - Y c) + Int.fract u * (Y (⌊u⌋ + 1) - Y c) := by
    unfold interpolated; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg t0, abs_of_nonneg (sub_nonneg.2 t1)]
  nlinarith [mul_le_mul_of_nonneg_left a (sub_nonneg.2 t1), mul_le_mul_of_nonneg_left b t0]

/-- The distance from the interpolation to the value at the site on the left. -/
lemma interpolated_left (Y : Profile ℝ) (u : ℝ) :
    |interpolated Y u - Y ⌊u⌋| ≤ oscillation 1 ⌊u⌋ Y :=
  interpolated_osc Y (by simp) (by simp)

/-! ### The rescaled path -/

/-- The rescaled path as a continuous function. -/
def scaledCurve (n : ℝ) (Y : Profile ℝ) : C(ℝ, ℝ) :=
  ⟨scaledPath n Y, ((interpolated_cont Y).comp (continuous_const.mul continuous_id)).div_const _⟩

lemma scaledCurve_apply (n : ℝ) (Y : Profile ℝ) (x : ℝ) :
    scaledCurve n Y x = scaledPath n Y x := rfl

lemma scaledCurve_measurable (n : ℝ) : Measurable (scaledCurve n) := by
  refine ContinuousMap.measurable_iff_eval.2 fun x => ?_
  simp only [scaledCurve_apply, scaledPath, interpolated]
  have m (i : ℤ) : Measurable fun Y : Profile ℝ => Y i := measurable_pi_apply i
  exact (((m _).const_mul _).add ((m _).const_mul _)).div_const _

/-- The two powers of n. -/
lemma scale_powers {n : ℝ} (hn : 1 ≤ n) : 1 ≤ n ^ (2 / 3 : ℝ) ∧ 1 ≤ n ^ (1 / 3 : ℝ) ∧
    (n ^ (1 / 3 : ℝ)) ^ 2 = n ^ (2 / 3 : ℝ) := by
  refine ⟨Real.one_le_rpow hn (by norm_num), Real.one_le_rpow hn (by norm_num), ?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  norm_num

lemma space_tendsto : Tendsto (fun n : ℝ => n ^ (2 / 3 : ℝ)) atTop atTop :=
  tendsto_rpow_atTop (by norm_num)

lemma height_tendsto : Tendsto (fun n : ℝ => n ^ (1 / 3 : ℝ)) atTop atTop :=
  tendsto_rpow_atTop (by norm_num)

/-! ### Moments -/

variable {σ : Law} [IsProbabilityMeasure σ]

lemma oscillation_nonneg (N : ℕ) (c : ℤ) (Y : Profile ℝ) : 0 ≤ oscillation N c Y :=
  (abs_nonneg _).trans (Cell.SpatialOscillation.inside Y (x := c) (by omega) (by omega))

lemma le_one_add_fourth (t : ℝ) : |t| ≤ 1 + t ^ 4 := by
  rcases abs_cases t with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
    nlinarith [sq_nonneg (t ^ 2 - 1), sq_nonneg (t - 1), sq_nonneg (t + 1), sq_nonneg t]

/-- Bounded first moments of the rescaled path at a point. -/
lemma scaledCurve_moment (hp : ProfileInput σ) (x : ℝ) : ∃ C : ℝ, ∀ n : ℝ, 1 ≤ n →
    Integrable (fun Y => scaledCurve n Y x) σ ∧ ∫ Y, |scaledCurve n Y x| ∂σ ≤ C := by
  obtain ⟨h0, hi, _, _, C, _, hC, h⟩ := hp
  refine ⟨1 + C * (|x| + 3) ^ 2, fun n hn => ?_⟩
  obtain ⟨hs, hr, e⟩ := scale_powers hn
  set s := n ^ (2 / 3 : ℝ)
  set r := n ^ (1 / 3 : ℝ)
  have hr0 : 0 < r := by linarith
  let N : ℕ := ⌈s * |x|⌉₊ + 1
  have hN : (N : ℝ) ≤ s * (|x| + 3) := by
    have := Nat.ceil_lt_add_one (a := s * |x|) (by positivity)
    simp only [N]
    push_cast
    nlinarith [abs_nonneg x]
  obtain ⟨_, ho⟩ := h N (by omega)
  obtain ⟨o1, o2⟩ := ho 0
  have I : Integrable (fun Y => scaledCurve n Y x) σ := by
    simp only [scaledCurve_apply, scaledPath, interpolated]
    exact (((hi _).1.const_mul _).add ((hi _).1.const_mul _)).div_const _
  refine ⟨I, ?_⟩
  have near : -(N : ℤ) ≤ ⌊s * x⌋ ∧ ⌊s * x⌋ + 1 ≤ N := by
    have a : |s * x| ≤ ⌈s * |x|⌉₊ := by
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ s)]
      exact Nat.le_ceil _
    obtain ⟨a1, a2⟩ := abs_le.1 a
    constructor
    · rw [Int.le_floor]
      simp only [N]
      push_cast
      linarith
    · have : ⌊s * x⌋ ≤ (⌈s * |x|⌉₊ : ℤ) := by
        rw [← Int.cast_le (R := ℝ)]
        exact (Int.floor_le _).trans (by exact_mod_cast a2)
      simp only [N]
      push_cast
      omega
  have bd : ∀ᵐ Y ∂σ, |scaledCurve n Y x| ≤ 1 + oscillation N 0 Y ^ 4 / r ^ 4 := by
    filter_upwards [h0] with Y hY
    have a := interpolated_osc Y (u := s * x) (c := 0) (N := N) (by omega) (by omega)
    rw [hY, sub_zero] at a
    have b : |scaledCurve n Y x| ≤ |oscillation N 0 Y / r| := by
      rw [scaledCurve_apply, scaledPath, abs_div, abs_div, abs_of_nonneg (oscillation_nonneg N 0 Y)]
      exact div_le_div_of_nonneg_right a (abs_nonneg _)
    refine b.trans ((le_one_add_fourth _).trans (le_of_eq ?_))
    rw [div_pow]
  refine (integral_mono_ae I.abs ((integrable_const _).add (o1.div_const _)) bd).trans ?_
  change ∫ Y, (1 + oscillation N 0 Y ^ 4 / r ^ 4) ∂σ ≤ _
  rw [integral_add (integrable_const _) (o1.div_const _), integral_div]
  simp only [integral_const, probReal_univ, one_smul]
  have r4 : r ^ 4 = s ^ 2 := by rw [← e]; ring
  have : (∫ Y, oscillation N 0 Y ^ 4 ∂σ) / r ^ 4 ≤ C * (|x| + 3) ^ 2 := by
    rw [div_le_iff₀ (by positivity), r4]
    refine o2.trans ?_
    have := pow_le_pow_left₀ (Nat.cast_nonneg N) hN 2
    nlinarith [mul_le_mul_of_nonneg_left this hC.le]
  linarith

/-! ### The modulus of continuity -/

/-- If all oscillations over the blocks of length L are small then the path is steady. -/
lemma steady_of_blocks {n d e : ℝ} {k L Q : ℕ} (hL : 0 < L) {s r : ℝ} (hs : s = n ^ (2 / 3 : ℝ))
    (hr : r = n ^ (1 / 3 : ℝ)) (hs1 : 1 ≤ s) (hr0 : 0 < r) (hd : s * d + 1 ≤ L)
    (hQ : s * k + 1 ≤ L * Q) {Y : Profile ℝ}
    (h : ∀ q ∈ Finset.Icc (-(Q : ℤ)) Q, oscillation (2 * L) (q * L) Y < e * r / 2) :
    SteadyOn k d e (scaledCurve n Y) := by
  have hL' : (0 : ℤ) < L := by exact_mod_cast hL
  intro x hx y hy hxy
  have f1 := Int.floor_le (s * x)
  have f2 := Int.lt_floor_add_one (s * x)
  have g1 := Int.floor_le (s * y)
  have g2 := Int.lt_floor_add_one (s * y)
  obtain ⟨m1, m2⟩ := abs_le.1 hxy
  have u1 : s * (x - y) ≤ s * d := mul_le_mul_of_nonneg_left m2 (by linarith)
  have u2 : s * (-d) ≤ s * (x - y) := mul_le_mul_of_nonneg_left m1 (by linarith)
  have v1 : ⌊s * x⌋ ≤ ⌊s * y⌋ + L := by
    have : (⌊s * x⌋ : ℝ) < ⌊s * y⌋ + L + 1 := by nlinarith
    have : ⌊s * x⌋ < ⌊s * y⌋ + L + 1 := by exact_mod_cast this
    omega
  have v2 : ⌊s * y⌋ ≤ ⌊s * x⌋ + L := by
    have : (⌊s * y⌋ : ℝ) < ⌊s * x⌋ + L + 1 := by nlinarith
    have : ⌊s * y⌋ < ⌊s * x⌋ + L + 1 := by exact_mod_cast this
    omega
  have q1 := Int.mul_ediv_add_emod ⌊s * x⌋ L
  have q2 := Int.emod_nonneg ⌊s * x⌋ hL'.ne'
  have q3 := Int.emod_lt_of_pos ⌊s * x⌋ hL'
  set q := ⌊s * x⌋ / (L : ℤ)
  have q0 : (L : ℤ) * q = q * L := mul_comm _ _
  have w1 : -((L : ℤ) * Q) ≤ ⌊s * x⌋ := by
    rw [Int.le_floor]
    push_cast
    nlinarith [hx.1, mul_le_mul_of_nonneg_left hx.1 (by linarith : (0 : ℝ) ≤ s)]
  have w2 : ⌊s * x⌋ ≤ (L : ℤ) * Q := by
    rw [← Int.cast_le (R := ℝ)]
    push_cast
    nlinarith [hx.2, mul_le_mul_of_nonneg_left hx.2 (by linarith : (0 : ℝ) ≤ s)]
  have hq : q ∈ Finset.Icc (-(Q : ℤ)) Q := by
    rw [Finset.mem_Icc]
    constructor
    · by_contra hc
      push Not at hc
      nlinarith
    · by_contra hc
      push Not at hc
      nlinarith
  have o := h q hq
  have a := interpolated_osc Y (u := s * x) (c := q * L) (N := 2 * L)
    (by push_cast; omega) (by push_cast; omega)
  have b := interpolated_osc Y (u := s * y) (c := q * L) (N := 2 * L)
    (by push_cast; omega) (by push_cast; omega)
  rw [scaledCurve_apply, scaledCurve_apply, scaledPath, scaledPath, ← hs, ← hr, ← sub_div, abs_div,
    abs_of_pos hr0, div_le_iff₀ hr0]
  calc |interpolated Y (s * x) - interpolated Y (s * y)|
      = |(interpolated Y (s * x) - Y (q * L)) - (interpolated Y (s * y) - Y (q * L))| := by ring_nf
    _ ≤ _ := (abs_sub _ _).trans (by linarith)

/-- **Tightness of the modulus.** -/
theorem path_steady (hp : ProfileInput σ) (k : ℕ) (e : ℝ) (he : 0 < e) (η : ℝ≥0∞) (hη : 0 < η) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ n in atTop, σ {Y | ¬ SteadyOn k d e (scaledCurve n Y)} ≤ η := by
  obtain ⟨_, _, _, _, C, _, hC, h⟩ := hp
  obtain ⟨t, ht, htη⟩ : ∃ t : ℝ, 0 < t ∧ ENNReal.ofReal t ≤ η := by
    rcases eq_or_ne η ∞ with rfl | hf
    · exact ⟨1, one_pos, le_top⟩
    · exact ⟨η.toReal, ENNReal.toReal_pos hη.ne' hf, (ENNReal.ofReal_toReal hf).le⟩
  let K : ℝ := 256 * C * (2 * k + 7) / e ^ 4
  have hK : 0 < K := by positivity
  let d : ℝ := min 1 (t / K)
  have hd : 0 < d := lt_min one_pos (by positivity)
  have hd1 : d ≤ 1 := min_le_left _ _
  have hdK : K * d ≤ t := by
    have := mul_le_mul_of_nonneg_left (min_le_right 1 (t / K)) hK.le
    rwa [mul_div_cancel₀ _ hK.ne'] at this
  refine ⟨d, hd, ?_⟩
  filter_upwards [eventually_ge_atTop 1,
    space_tendsto.eventually (eventually_ge_atTop (2 / d))] with n hn hsd
  obtain ⟨hs, hr, er⟩ := scale_powers hn
  set s := n ^ (2 / 3 : ℝ) with es
  set r := n ^ (1 / 3 : ℝ) with err
  have hr0 : 0 < r := by linarith
  have hs0 : 0 < s := by linarith
  rw [div_le_iff₀ hd] at hsd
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
  have sub : {Y | ¬ SteadyOn k d e (scaledCurve n Y)} ⊆
      ⋃ q ∈ Finset.Icc (-(Q : ℤ)) Q, {Y | (e * r / 2) ^ 4 ≤ oscillation (2 * L) (q * L) Y ^ 4} := by
    intro Y hY
    by_contra hc
    simp only [mem_iUnion, not_exists, mem_ofPred_eq, not_le] at hc
    exact hY (steady_of_blocks (by omega) es err hs hr0 L1 hQ fun q hq =>
      lt_of_pow_lt_pow_left₀ 4 (by positivity) (hc q hq))
  have each (q : ℤ) : σ {Y | (e * r / 2) ^ 4 ≤ oscillation (2 * L) (q * L) Y ^ 4} ≤
      ENNReal.ofReal (256 * C * d ^ 2 / e ^ 4) := by
    obtain ⟨o1, o2⟩ := (h (2 * L) (by omega)).2 (q * L)
    have m := mul_meas_ge_le_integral_of_nonneg (.of_forall fun Y => by positivity) o1
      ((e * r / 2) ^ 4)
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    have r4 : r ^ 4 = s ^ 2 := by rw [← er]; ring
    have c1 : (e * r / 2) ^ 4 = e ^ 4 * s ^ 2 / 16 := by rw [← r4]; ring
    have c2 : C * ((2 * L : ℕ) : ℝ) ^ 2 ≤ 16 * C * d ^ 2 * s ^ 2 := by
      push_cast
      have := pow_le_pow_left₀ (Nat.cast_nonneg L) L2 2
      nlinarith [mul_le_mul_of_nonneg_left this hC.le]
    rw [c1] at m
    rw [c1, le_div_iff₀ (by positivity)]
    have : 0 < s ^ 2 := by positivity
    refine le_of_mul_le_mul_right ?_ this
    nlinarith
  refine (measure_mono sub).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum fun q _ => each q).trans (le_trans ?_ htη)))
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ hdK)
  have card : (((Finset.Icc (-(Q : ℤ)) Q).card : ℕ) : ℝ) = 2 * Q + 1 := by
    rw [Int.card_Icc]
    have : ((Q : ℤ) + 1 - -(Q : ℤ)).toNat = 2 * Q + 1 := by omega
    rw [this]; push_cast; ring
  rw [card]
  have e4 : 0 < e ^ 4 := by positivity
  calc (2 * (Q : ℝ) + 1) * (256 * C * d ^ 2 / e ^ 4)
      = ((2 * (Q : ℝ) + 1) * d) * (256 * C * d / e ^ 4) := by ring
    _ ≤ (2 * k + 7) * (256 * C * d / e ^ 4) := mul_le_mul_of_nonneg_right Q2 (by positivity)
    _ = K * d := by simp only [K]; ring

end TetrominoDeposition.Goe.Scaling
