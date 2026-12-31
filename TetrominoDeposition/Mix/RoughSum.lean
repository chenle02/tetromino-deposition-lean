/-
Le Chen. The sum over the prices, E:mix-n-g02-8. The bound for a
failed local test and the bound for the time near a tie give `RoughTouchSmall`. The radius of
the test is chosen first and the wait second. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.WaitRead
public import TetrominoDeposition.Mix.PriceCount

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix

open Graphical (Counts Time)
open Ages (Diagram)

/-- The prices of the tests beat the growth of the time near a tie, as om < lam. -/
lemma rough_series {c om lam K D : ℝ} (hc : 0 < c) (hol : om < lam) (hl : lam < 1)
    (hK : 0 ≤ K) (hD : 0 ≤ D) :
    Summable fun l : ℕ => Real.exp (-(c * (2:ℝ) ^ ((l:ℝ) * (1 - om)))) *
      (K * Real.exp (K * (1 + D * 2^l) ^ (1 - lam))) := by
  have h2 : (0:ℝ) ≤ 2 := by norm_num
  have ht : 0 < 1 - lam := by linarith
  have hs : 0 < 1 - om := by linarith
  have g : Summable fun l : ℕ => K * Real.exp ((l:ℝ) * (-1)) :=
    (Real.summable_exp_nat_mul_iff.2 (by norm_num)).mul_left K
  refine Summable.of_norm_bounded_eventually_nat g ?_
  -- the power of the allowance is small against the price
  have e1 : ∀ᶠ l : ℕ in atTop, K * (1 + D) ^ (1 - lam) ≤ c/2 * ((2:ℝ)^l) ^ (lam - om) :=
    (((tendsto_rpow_atTop (by linarith : 0 < lam - om)).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).const_mul_atTop
        (half_pos hc)).eventually_ge_atTop _
  -- the exponent l is small against the price
  have e2 : ∀ᶠ l : ℕ in atTop, (l:ℝ) ≤ c/2 * ((2:ℝ) ^ (1 - om)) ^ l := by
    have h := tendsto_pow_const_div_const_pow_of_one_lt 1
      (Real.one_lt_rpow one_lt_two hs)
    filter_upwards [h.eventually_le_const (half_pos hc)] with l hl'
    rw [pow_one, div_le_iff₀ (by positivity)] at hl'
    exact hl'
  filter_upwards [e1,e2] with l h1 h2'
  have hx : (0:ℝ) < 2^l := by positivity
  have hx1 : (1:ℝ) ≤ 2^l := one_le_pow₀ one_le_two
  have p1 : (2:ℝ) ^ ((l:ℝ) * (1 - om)) = ((2:ℝ)^l) ^ (1 - om) := by
    rw [Real.rpow_mul h2, Real.rpow_natCast]
  have p2 : ((2:ℝ) ^ (1 - om)) ^ l = ((2:ℝ)^l) ^ (1 - om) := by
    rw [← p1, mul_comm, Real.rpow_mul h2, Real.rpow_natCast]
  have p3 : ((2:ℝ)^l) ^ (1 - om) = ((2:ℝ)^l) ^ (lam - om) * ((2:ℝ)^l) ^ (1 - lam) := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  have p4 : (1 + D * 2^l) ^ (1 - lam) ≤ (1 + D) ^ (1 - lam) * ((2:ℝ)^l) ^ (1 - lam) := by
    rw [← Real.mul_rpow (by linarith) hx.le]
    exact Real.rpow_le_rpow (by positivity) (by nlinarith) ht.le
  have p5 : K * (1 + D * 2^l) ^ (1 - lam) ≤ c/2 * ((2:ℝ)^l) ^ (1 - om) := by
    calc _ ≤ K * ((1 + D) ^ (1 - lam) * ((2:ℝ)^l) ^ (1 - lam)) := mul_le_mul_of_nonneg_left p4 hK
      _ = K * (1 + D) ^ (1 - lam) * ((2:ℝ)^l) ^ (1 - lam) := by ring
      _ ≤ c/2 * ((2:ℝ)^l) ^ (lam - om) * ((2:ℝ)^l) ^ (1 - lam) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by rw [p3]; ring
  rw [Real.norm_of_nonneg (by positivity), mul_left_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK
  rw [p1]
  rw [p2] at h2'
  linarith

/-- The tail of a convergent series of prices. -/
lemma small_tail {f : ℕ → ℝ≥0∞} (hf : ∑' l, f l ≠ ⊤) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ L : ℕ, 2 ≤ L ∧ (∑' l, if L < l then f l else 0) ≤ ε := by
  have h := (ENNReal.tendsto_tsum_compl_atTop_zero hf).comp tendsto_finset_range
  obtain ⟨L,hL,h2⟩ := ((h.eventually_le_const hε).and (eventually_ge_atTop 2)).exists
  refine ⟨L,h2,le_trans ?_ hL⟩
  change _ ≤ ∑' x : {x : ℕ | x ∉ Finset.range L}, f x
  rw [tsum_subtype]
  refine tsum_le_tsum fun l => ?_
  split_ifs with hl
  · rw [indicator_of_mem (by simpa using hl.le)]
  · exact zero_le

/-- The two terms of the bound for a failed test as one series. -/
def roughCoef (a b : ℝ≥0∞) (e : ℕ → ℝ≥0∞) (L l : ℕ) : ℝ≥0∞ :=
  (if l = L then a else 0) + if L < l then b * e l else 0

lemma roughCoef_sum (a b : ℝ≥0∞) (e t : ℕ → ℝ≥0∞) (L : ℕ) :
    ∑' l, roughCoef a b e L l * t l =
      a * t L + b * ∑' l, if L < l then e l * t l else 0 := by
  simp only [roughCoef, add_mul]
  rw [tsum_add, ← ENNReal.tsum_mul_left]
  congr 1
  · rw [tsum_eq_single L fun l hl => by rw [ite_eq_right hl, zero_mul], ite_eq_left rfl]
  · refine tsum_congr fun l => ?_
    split_ifs
    · exact mul_assoc _ _ _
    · simp

variable {S : Type*} [MeasurableSpace S] (X : Diagram S) {T : ℝ} {m : ℕ}

/-- Summed over the prices and integrated over the cut, each allowance costs its touch time. -/
lemma cost_sum (hT : 0 ≤ T) (hm : 1 ≤ m) (p : ℕ) (g : ℕ → ℝ≥0∞) (H : ℕ → ℝ) :
    ∑' a : ℤ, priceWeight X p a *
        ∫⁻ r in Ioc 0 T, ∑' l, g l * X.law (touches X T r m a (H l)) =
      ∑' l, g l * touchTime X T m p (H l) := by
  have hf (a : ℤ) (l : ℕ) := touch_meas X hT hm a (H l)
  calc _ = ∑' a : ℤ, ∑' l, g l * (priceWeight X p a *
          ∫⁻ r in Ioc 0 T, X.law (touches X T r m a (H l))) := by
        refine tsum_congr fun a => ?_
        rw [lintegral_tsum fun l => (hf a l).const_mul _, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun l => ?_
        rw [lintegral_const_mul'' _ (hf a l), mul_left_comm]
    _ = _ := by
        rw [tsum_comm]
        exact tsum_congr fun l => ENNReal.tsum_mul_left

/-- **Step 5 without the spatial input.** The bound for a failed test and the bound for the time
near a tie give a small total cost of the failed waits. -/
theorem rough_small.{v} (hF : FailedTouch.{v}) (hJ : UniformTouchTime.{v}) :
    RoughTouchSmall.{v} := by
  intro δ hδ
  obtain ⟨lam,C,h0,h1,time⟩ := hJ
  obtain ⟨A,D,c,hA,hD,hc,fail⟩ := hF (lam/2) (by linarith) (by linarith)
  have hA0 : 0 < A := by linarith
  let K : ℝ := |C 0| + 1
  have hK : 0 < K := by positivity
  let J : ℕ → ℝ := fun l => K * Real.exp (K * (1 + D * 2^l) ^ (1 - lam))
  have hJ0 (l) : 0 < J l := by positivity
  let e : ℕ → ℝ := fun l => Real.exp (-(c * (2:ℝ) ^ ((l:ℝ) * (1 - lam/2))))
  have sm : Summable fun l => e l * J l :=
    rough_series hc (by linarith) h1 hK.le (by linarith)
  -- the radius
  obtain ⟨L,hL,tail⟩ := small_tail (f := fun l => ENNReal.ofReal (e l * J l))
    sm.tsum_ofReal_ne_top (ε := ENNReal.ofReal (δ/(2*A))) (ENNReal.ofReal_pos.2 (by positivity))
  -- the wait
  let q : ℝ := δ/(2*A*J L)
  have hq : 0 < q := div_pos hδ (mul_pos (by positivity) (hJ0 L))
  obtain ⟨κ₀,hκ₀,wait⟩ := wait_small.{v} hq
  let κ : ℝ := min κ₀ (min (1/8) (δ/2))
  have hκ : 0 < κ := lt_min hκ₀ (lt_min (by norm_num) (half_pos hδ))
  have k1 : κ ≤ κ₀ := min_le_left _ _
  have k2 : κ ≤ 1/8 := (min_le_right _ _).trans (min_le_left _ _)
  have k3 : κ ≤ δ/2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨κ,hκ,by linarith,by linarith,fun S _ X T hαT hκT m hm => ?_⟩
  have hT : 0 < T := X.pos.trans_le hαT
  have hR : (4 : Time) ≤ 2^L := by
    calc (4 : Time) = 2^2 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ one_le_two hL
  have hR' : (4:ℝ) ≤ ((2^L : Time) : ℝ) := by exact_mod_cast hR
  let H : ℕ → ℝ := fun l => 1 + D * 2^l
  let g := roughCoef (ENNReal.ofReal (A*q)) (ENNReal.ofReal A) (fun l => ENNReal.ofReal (e l)) L
  -- one cut and one price
  have one (a : ℤ) (r : ℝ) (hr : r ∈ Ioc (T/2) T) :
      X.law (roughTouch X κ T r m a) ≤ ∑' l, g l * X.law (touches X T r m a (H l)) := by
    have hr0 : 0 < r := (half_pos hT).trans hr.1
    lift r to Time using hr0.le
    have hκr : κ ≤ r := by linarith [hr.1]
    have read := wait_read X (R := 2^L) hκ (by linarith) hR hκr
    have h := fail S X T r (by exact_mod_cast hr0) hr.2 m hm a 1 zero_le_one L q hq.le
      (waitRead X.α X.drift κ (2^L) r) (waitRead_meas _ _ _ _ _) fun i => by
        refine ENNReal.toReal_le_of_le_ofReal hq.le ?_
        refine (measure_mono_ae ?_).trans (wait S X κ r hκ k1 hκr i)
        filter_upwards [read] with ω hω h using (hω i).1 h
    rw [roughCoef_sum]
    refine (measure_mono_ae ?_).trans h
    filter_upwards [read] with ω hω h
    exact ⟨h.2,(hω _).2 h.1⟩
  -- the time near a tie at the price weight one
  have bound (l) : touchTime X T m 0 (H l) ≤ ENNReal.ofReal (J l) := by
    have hH : 1 ≤ H l := le_add_of_nonneg_right (by positivity)
    refine (time S X T hαT m hm 0 (H l) hH).trans (ENNReal.ofReal_le_ofReal ?_)
    have hm0 : priceMoment X T m 0 = 1 := by simp [priceMoment]
    have hC : C 0 ≤ K := (le_abs_self _).trans (by simp [K])
    rw [hm0, mul_one]
    have hp : 0 ≤ H l ^ (1 - lam) := by positivity
    exact mul_le_mul hC (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hC hp))
      (Real.exp_pos _).le hK.le
  calc ENNReal.ofReal X.d * ∑' a : ℤ, ∫⁻ r in Ioc (T/2) T, X.law (roughTouch X κ T r m a)
      = ∑' a : ℤ, priceWeight X 0 a * ∫⁻ r in Ioc (T/2) T, X.law (roughTouch X κ T r m a) := by
        rw [← ENNReal.tsum_mul_left]
        simp only [priceWeight, pow_zero, mul_one]
    _ ≤ ∑' a : ℤ, priceWeight X 0 a *
          ∫⁻ r in Ioc 0 T, ∑' l, g l * X.law (touches X T r m a (H l)) := by
        refine tsum_le_tsum fun a => mul_le_mul_right ?_ _
        exact (setLIntegral_mono' measurableSet_Ioc (one a)).trans
          (lintegral_mono_set (Ioc_subset_Ioc_left (by linarith)))
    _ = ∑' l, g l * touchTime X T m 0 (H l) := cost_sum X hT.le hm 0 g H
    _ ≤ ∑' l, g l * ENNReal.ofReal (J l) :=
        tsum_le_tsum fun l => mul_le_mul_right (bound l) _
    _ = ENNReal.ofReal (A*q) * ENNReal.ofReal (J L) + ENNReal.ofReal A *
          ∑' l, if L < l then ENNReal.ofReal (e l) * ENNReal.ofReal (J l) else 0 :=
        roughCoef_sum _ _ _ _ _
    _ ≤ ENNReal.ofReal (δ/2) + ENNReal.ofReal (δ/2) := by
        refine add_le_add (le_of_eq ?_) ?_
        · rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have := (hJ0 L).ne'
          simp only [q]
          field_simp
        · simp only [← ENNReal.ofReal_mul (Real.exp_pos _).le, e]
          refine (mul_le_mul_right tail _).trans (le_of_eq ?_)
          rw [← ENNReal.ofReal_mul hA0.le]
          congr 1
          field_simp
    _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- What is left of step 5 is the bound for a failed local test. -/
theorem rough_supply.{v} (h : FailedTouchSupply.{v}) : RoughTouchSupply.{v} :=
  fun hJ hR => rough_small (h hR) hJ

end TetrominoDeposition.Mix
