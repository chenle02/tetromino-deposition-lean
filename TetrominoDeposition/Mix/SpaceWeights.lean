/-
Le Chen. L:mix-a5, step 3: the weighted sum over the prices. The rough
touches at all levels are paid by E:mix-32, and the first line of E:mix-6 follows. Book,
Chapter 19.
-/
module

public import TetrominoDeposition.Mix.SpaceRough
public import TetrominoDeposition.Cell.IncrementSupplyClosure

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TetrominoDeposition.Mix

open Ages (Diagram)
open Graphical Cell Cell.IncrementSupply Cell.Competition

universe v

/-- One level of the bonds and one larger allowance. -/
lemma level_pays {D E K Θ e x : ℝ} (hx : 0 ≤ x) (hKΘ : 0 ≤ K * Θ) (n l : ℕ)
    (hnl : (16:ℝ) * 2^n ≤ D * 2^l) (he : 0 ≤ e) (hE : (8:ℝ)^l * (e * x) ≤ E) :
    (2:ℝ)^n * (e * (K * Θ * x)) ≤ (1/2)^n * ((1/2)^l * (D^2 * E * (K * Θ))) := by
  have p : (0:ℝ) < 2^n := by positivity
  have h2 : (2:ℝ)^n ≤ (1/2)^n * (D^2 * ((1/2)^l * 8^l)) := by
    have e3 : ((1/2:ℝ)^l * 8^l) = ((2:ℝ)^l)^2 := by
      rw [← mul_pow, ← pow_mul, mul_comm l 2, pow_mul]; norm_num
    have e4 : (2:ℝ)^n = (1/2)^n * (2^n)^2 := by
      rw [sq, ← mul_assoc, ← mul_pow]; norm_num
    rw [e3, ← mul_pow]
    calc (2:ℝ)^n = (1/2)^n * (2^n)^2 := e4
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le (by linarith) 2) (by positivity)
  calc (2:ℝ)^n * (e * (K * Θ * x)) ≤
        (1/2)^n * (D^2 * ((1/2)^l * 8^l)) * (e * (K * Θ * x)) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = (1/2)^n * ((1/2)^l * (D^2 * (8^l * (e * x)) * (K * Θ))) := by ring
    _ ≤ _ := by gcongr

/-- The double sum over the levels and the allowances. -/
lemma levels_sum {F : ℕ → ℕ → ℝ≥0∞} {G : ℝ≥0∞}
    (h : ∀ n l, 2^n * F n l ≤ ENNReal.ofReal ((1/2:ℝ)^n) * (ENNReal.ofReal ((1/2:ℝ)^l) * G))
    (A : ℝ≥0∞) : ∑' n : ℕ, 24 * 2^n * (A * ∑' l : ℕ, F n l) ≤ 96 * (A * G) := by
  calc _ = ∑' n : ℕ, 24 * A * ∑' l : ℕ, 2^n * F n l := by
        refine tsum_congr fun n => ?_
        rw [ENNReal.tsum_mul_left]; ring
    _ ≤ ∑' n : ℕ, 24 * A * ∑' l : ℕ, ENNReal.ofReal ((1/2:ℝ)^n) *
          (ENNReal.ofReal ((1/2:ℝ)^l) * G) :=
        tsum_le_tsum fun n => mul_le_mul_right (tsum_le_tsum fun l => h n l) _
    _ = 96 * (A * G) := by
        simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, sum_halves]
        ring

section Counts

variable {S : Type v} [MeasurableSpace S] (X : Diagram S) {T : ℝ} {m : ℕ}

/-- The sum over the prices of the cost of the failed tests. -/
lemma loss_sum (hT : 0 ≤ T) (hm : 1 ≤ m) (p : ℕ) (om h A D c : ℝ) :
    ∑' a : ℤ, priceWeight X p a * ∫⁻ r in Ioc 0 T, lateLoss X T r m a om h A D c =
      ENNReal.ofReal A * ∑' l : ℕ, (if h ≤ D * 2 ^ l then
        ENNReal.ofReal (Real.exp (-c * (2:ℝ) ^ ((l:ℝ) * (1 - om)))) *
          touchCount X T m p (D * 2 ^ l) else 0) := by
  let F := fun (l : ℕ) (a : ℤ) (r : ℝ) => if h ≤ D * 2 ^ l then
    ENNReal.ofReal (Real.exp (-c * (2:ℝ) ^ ((l:ℝ) * (1 - om)))) *
      countCut X T m a (D * 2 ^ l) r else 0
  have mF (l a) : AEMeasurable (F l a) (volume.restrict (Ioc 0 T)) := by
    by_cases hl : h ≤ D * 2 ^ l
    · simp only [F, ite_eq_left hl]
      exact (cut_meas X hT hm a _).const_mul _
    · simp only [F, ite_eq_right hl]
      exact aemeasurable_const
  have one (a : ℤ) : ∫⁻ r in Ioc 0 T, lateLoss X T r m a om h A D c =
      ENNReal.ofReal A * ∑' l : ℕ, ∫⁻ r in Ioc 0 T, F l a r := by
    change ∫⁻ r in Ioc 0 T, ENNReal.ofReal A * ∑' l : ℕ, F l a r = _
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_tsum fun l => mF l a]
  simp_rw [one, mul_left_comm (priceWeight X p _), ← ENNReal.tsum_mul_left (a := priceWeight X p _)]
  rw [ENNReal.tsum_mul_left, tsum_comm]
  congr 1
  refine tsum_congr fun l => ?_
  by_cases hl : h ≤ D * 2 ^ l
  · simp only [F, ite_eq_left hl]
    simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_left_comm (priceWeight X p _)]
    rw [ENNReal.tsum_mul_left]
    rfl
  · simp only [F, ite_eq_right hl, lintegral_zero, mul_zero, tsum_zero]

/-- The touches alone are paid by the count. -/
lemma time_le_count (hm : 1 ≤ m) (p : ℕ) (h : ℝ) :
    ∑' a : ℤ, priceWeight X p a * ∫⁻ r in Ioc 0 T, X.law (touches X T r m a h) ≤
      touchCount X T m p h :=
  tsum_le_tsum fun a => mul_le_mul_right (setLIntegral_mono' measurableSet_Ioc fun _ hr =>
    touch_le_count X hr.2 hm a h) _

/-- The excess grows with the distance. -/
lemma excess_mono (hm : 1 ≤ m) (T : ℝ) (a : ℤ) :
    priceExcess X T m a ≤ priceExcess X T (m+1) a := by
  rw [excess_scale, excess_scale]
  refine mul_le_mul_of_nonneg_left ?_ (unit_pos X).le
  have := ((priceMoments.{v}).2 X.α S X.law X.N X.B X.clocks (X.physical T) (m:ℤ)
    (by exact_mod_cast hm)).2.2.1 a
  exact sub_nonneg.mp this

end Counts

/-- **The first line of E:mix-6.** -/
theorem excess_weights (hS : UniformSpatialSlope.{v}) (hU : UniformRange.{v})
    (hC : UniformTouchCount.{v}) : UniformExcessWeights.{v} := by
  obtain ⟨lam,Ct,l0,l1,hC⟩ := hC
  obtain ⟨A,D,c,hA,hD,hc,rough⟩ := rough_cost hS hU (om := lam/2) (by linarith) (by linarith)
  let K := fun p => max (Ct p) 0
  have K0 (p) : 0 ≤ K p := le_max_right _ _
  have D0 : 0 ≤ D := by linarith
  choose E hE hs using fun p => series_bound (c := c) (β := 1 - lam/2) (γ := 1 - lam) hc
    (by linarith) (by linarith) (K p) D0
  refine ⟨fun p => 102 * (K p * Real.exp (K p * 32 ^ (1 - lam))) + 96 * (A * (D^2 * E p * K p)),?_⟩
  intro S _ X T hT m hm
  refine ⟨excess_mono X hm T,fun p => ?_⟩
  have hT0 : 0 ≤ T := X.pos.le.trans hT
  set Θ := priceMoment X T m p with hΘ
  have Θ0 : 0 ≤ Θ := zero_le_one.trans (one_le_moment X hT m p)
  have count (h : ℝ) (hh : 1 ≤ h) : touchCount X T m p h ≤
      ENNReal.ofReal (K p * Θ * Real.exp (K p * h ^ (1 - lam))) := by
    refine (hC S X T hT m hm p h hh).trans (ENNReal.ofReal_le_ofReal ?_)
    have hk : Ct p ≤ K p := le_max_left _ _
    have hx : 0 ≤ h ^ (1 - lam) := Real.rpow_nonneg (by linarith) _
    exact mul_le_mul (mul_le_mul_of_nonneg_right hk Θ0)
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hk hx)) (Real.exp_pos _).le
      (mul_nonneg (K0 p) Θ0)
  set J := touchCount X T m p 32 with hJ
  let F : ℕ → ℕ → ℝ≥0∞ := fun n l => if (16:ℝ) * 2^n ≤ D * 2 ^ l then
    ENNReal.ofReal (Real.exp (-c * (2:ℝ) ^ ((l:ℝ) * (1 - lam/2)))) *
      touchCount X T m p (D * 2 ^ l) else 0
  let Q : ℕ → ℤ → ℝ≥0∞ := fun n a => ∫⁻ r in Ioc 0 T,
    X.law (touches X T r m a (16 * 2^n) ∩ roughWin X T r m a (2^n))
  -- one level of the bonds
  have level (n : ℕ) : ∑' a : ℤ, priceWeight X p a * Q n a ≤
      (if n < 2 then J else 0) + ENNReal.ofReal A * ∑' l : ℕ, F n l := by
    by_cases hn : n < 2
    · rw [ite_eq_left hn]
      refine le_trans ?_ le_self_add
      refine le_trans (tsum_le_tsum fun a => mul_le_mul_right
        (lintegral_mono fun r => measure_mono inter_subset_left) _) ?_
      refine (time_le_count X hm p _).trans (touchCount_mono X m p ?_)
      have : (2:ℝ)^n ≤ 2^1 := pow_le_pow_right₀ one_le_two (by omega)
      linarith
    · rw [ite_eq_right hn, zero_add, ← loss_sum X hT0 hm p (lam/2) (16 * 2^n) A D c]
      refine tsum_le_tsum fun a => mul_le_mul_right
        (setLIntegral_mono' measurableSet_Ioc fun r hr => ?_) _
      have key := rough S X T.toNNReal r.toNNReal (Real.toNNReal_pos.2 hr.1)
        (Real.toNNReal_le_toNNReal hr.2) m hm a n (by omega)
      rwa [Real.coe_toNNReal _ hT0, Real.coe_toNNReal _ hr.1.le] at key
  have pays (n l : ℕ) : 2^n * F n l ≤ ENNReal.ofReal ((1/2:ℝ)^n) *
      (ENNReal.ofReal ((1/2:ℝ)^l) * ENNReal.ofReal (D^2 * E p * (K p * Θ))) := by
    by_cases hnl : (16:ℝ) * 2^n ≤ D * 2 ^ l
    · simp only [F, ite_eq_left hnl]
      have h1 : 1 ≤ D * 2 ^ l := one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ one_le_two)
      refine (mul_le_mul_right (mul_le_mul_right (count _ h1) _) _).trans ?_
      rw [two_real, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (level_pays (Real.exp_pos _).le (mul_nonneg (K0 p) Θ0)
        n l hnl (Real.exp_pos _).le (hs p l))
    · simp only [F, ite_eq_right hnl, mul_zero]
      exact zero_le
  have small : ∑' n : ℕ, (24:ℝ≥0∞) * 2^n * (if n < 2 then J else 0) = 72 * J := by
    rw [tsum_eq_sum (s := Finset.range 2) fun n hn => by
      rw [ite_eq_right (by simpa using hn), mul_zero]]
    rw [Finset.sum_range_succ, Finset.sum_range_one, ite_eq_left (by norm_num),
      ite_eq_left (by norm_num)]
    ring
  calc _ ≤ ∑' a : ℤ, priceWeight X p a * (30 * (∫⁻ r in Ioc 0 T, X.law (touches X T r m a 8)) +
          ∑' n : ℕ, 24 * 2^n * Q n a) :=
        tsum_le_tsum fun a => mul_le_mul_right (gain_levels X hT hm a) _
    _ = 30 * (∑' a : ℤ, priceWeight X p a * ∫⁻ r in Ioc 0 T, X.law (touches X T r m a 8)) +
          ∑' n : ℕ, 24 * 2^n * ∑' a : ℤ, priceWeight X p a * Q n a := by
        simp_rw [mul_add, tsum_add, ← ENNReal.tsum_mul_left]
        congr 1
        · exact tsum_congr fun a => by ring
        · rw [tsum_comm]
          exact tsum_congr fun n => tsum_congr fun a => by ring
    _ ≤ 30 * J + (72 * J + 96 * (ENNReal.ofReal A *
          ENNReal.ofReal (D^2 * E p * (K p * Θ)))) := by
        refine add_le_add (mul_le_mul_right ((time_le_count X hm p 8).trans
          (touchCount_mono X m p (by norm_num))) _) ?_
        refine (tsum_le_tsum fun n => mul_le_mul_right (level n) _).trans ?_
        simp_rw [mul_add (24 * 2^_ : ℝ≥0∞), tsum_add]
        rw [small]
        exact add_le_add le_rfl (levels_sum pays _)
    _ = 102 * J + 96 * (ENNReal.ofReal A * ENNReal.ofReal (D^2 * E p * (K p * Θ))) := by ring
    _ ≤ 102 * ENNReal.ofReal (K p * Θ * Real.exp (K p * 32 ^ (1 - lam))) +
          96 * (ENNReal.ofReal A * ENNReal.ofReal (D^2 * E p * (K p * Θ))) := by
        gcongr
        exact count 32 (by norm_num)
    _ = _ := by
        have e1 : (102:ℝ≥0∞) = ENNReal.ofReal 102 := (ENNReal.ofReal_ofNat 102).symm
        have e2 : (96:ℝ≥0∞) = ENNReal.ofReal 96 := (ENNReal.ofReal_ofNat 96).symm
        have h1 := K0 p
        have h2 := (hE p).le
        have h3 : 0 ≤ A := by linarith
        rw [e1, e2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul h3,
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

end TetrominoDeposition.Mix
