/-
Le Chen. The oscillation of the two-sided motion on an interval of length l exceeds a with
probability at most C (l / a²)^p, for every large p. Dyadic chaining. Book, Chapter 18 (there
with an exponential martingale).
-/
module

public import TetrominoDeposition.Goe.Jump.Brownian
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter Topology
open scoped NNReal ENNReal

namespace TetrominoDeposition.Goe.Jump

/-- Chaining at the dyadic sites. -/
lemma dyadic_chain {f : ℝ → ℝ} {l : ℝ} {δ : ℕ → ℝ} (hδ : ∀ n, 0 ≤ δ n)
    (h : ∀ n j : ℕ, j < 2 ^ n → |f ((j + 1 : ℕ) * (l / 2 ^ n)) - f (j * (l / 2 ^ n))| ≤ δ n) :
    ∀ n j : ℕ, j ≤ 2 ^ n → |f (j * (l / 2 ^ n)) - f 0| ≤ ∑ i ∈ Finset.range (n + 1), δ i := by
  intro n
  induction n with
  | zero =>
    intro j hj
    have h0 := h 0 0 (by norm_num)
    simp only [pow_zero, Nat.le_one_iff_eq_zero_or_eq_one] at hj
    rcases hj with rfl | rfl
    · simpa using hδ 0
    · simpa using h0
  | succ n ih =>
    intro j hj
    have half (i : ℕ) : ((2 * i : ℕ) : ℝ) * (l / 2 ^ (n + 1)) = i * (l / 2 ^ n) := by
      push_cast
      rw [pow_succ]
      field_simp
    rw [Finset.sum_range_succ]
    rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
    · rw [half]
      have := ih i (by rw [pow_succ] at hj; omega)
      linarith [hδ (n + 1)]
    · have h1 := h (n + 1) (2 * i) (by omega)
      have h2 := ih i (by rw [pow_succ] at hj; omega)
      rw [half] at h1
      have := abs_sub_le (f ((2 * i + 1 : ℕ) * (l / 2 ^ (n + 1)))) (f (i * (l / 2 ^ n))) (f 0)
      linarith

/-- Chaining for a continuous function. -/
lemma chain {f : ℝ → ℝ} (hf : Continuous f) {l a : ℝ} (hl : 0 < l) {δ : ℕ → ℝ}
    (hδ : ∀ n, 0 ≤ δ n) (sum : ∀ n, ∑ i ∈ Finset.range n, δ i ≤ a)
    (h : ∀ n j : ℕ, j < 2 ^ n → |f ((j + 1 : ℕ) * (l / 2 ^ n)) - f (j * (l / 2 ^ n))| ≤ δ n)
    {u : ℝ} (hu : u ∈ Icc 0 l) : |f u - f 0| ≤ a := by
  let j (n : ℕ) : ℕ := ⌊u / (l / 2 ^ n)⌋₊
  have p (n : ℕ) : 0 < l / 2 ^ n := by positivity
  have lo (n) : (j n : ℝ) * (l / 2 ^ n) ≤ u :=
    (le_div_iff₀ (p n)).1 (Nat.floor_le (div_nonneg hu.1 (p n).le))
  have hi (n) : u < (j n + 1) * (l / 2 ^ n) := (div_lt_iff₀ (p n)).1 (Nat.lt_floor_add_one _)
  have jn (n) : j n ≤ 2 ^ n := by
    have : (j n : ℝ) ≤ (2 ^ n : ℕ) := by
      have h1 := (lo n).trans hu.2
      have h2 : (j n : ℝ) * (l / 2 ^ n) = j n / 2 ^ n * l := by ring
      rw [h2] at h1
      have h3 : (j n : ℝ) / 2 ^ n ≤ 1 := by
        by_contra hc
        nlinarith [not_le.1 hc]
      push_cast
      exact (div_le_one (by positivity)).1 h3
    exact_mod_cast this
  have t0 : Tendsto (fun n : ℕ => l / 2 ^ n) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul l
    simpa [div_eq_mul_inv] using this
  have t1 : Tendsto (fun n => (j n : ℝ) * (l / 2 ^ n)) atTop (𝓝 u) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using (tendsto_const_nhds (x := u)).sub t0) tendsto_const_nhds
      (fun n => ?_) lo
    have := hi n
    simp only
    linarith
  have t2 := (((hf.tendsto u).comp t1).sub_const (f 0)).abs
  exact le_of_tendsto' t2 fun n => (dyadic_chain hδ h n (j n) (jn n)).trans (sum _)

variable {S : Type} [MeasurableSpace S] {Q : Measure S} {B : S → ℝ → ℝ}

/-- The tail of one increment. -/
lemma increment_tail (hB : TwoSidedMotion Q B) (p : ℕ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ x y a : ℝ, 0 < a →
      Q {σ | a < |B σ y - B σ x|} ≤ C * ENNReal.ofReal ((|y - x| / a ^ 2) ^ p) := by
  let g := gaussianReal 0 2
  have fin : ∫⁻ x, ENNReal.ofReal (x ^ (2 * p)) ∂g ≠ ⊤ := by
    have m : MemLp id ((2 * p : ℕ) : ℝ≥0∞) g := by
      have := memLp_id_gaussianReal (μ := 0) (v := 2) ((2 * p : ℕ) : ℝ≥0)
      simpa using this
    have i := m.integrable_norm_pow'
    have e : (fun x : ℝ => ‖id x‖ ^ (2 * p)) = fun x => x ^ (2 * p) := by
      ext x
      rw [id, Real.norm_eq_abs, pow_mul, sq_abs, ← pow_mul]
    rw [e] at i
    rw [← ofReal_integral_eq_lintegral_ofReal i (.of_forall fun x => by
      change 0 ≤ x ^ (2 * p); rw [pow_mul]; positivity)]
    exact ENNReal.ofReal_ne_top
  refine ⟨_, fin, fun x y a ha => ?_⟩
  set d := |y - x| with hd
  have d0 : 0 ≤ d := abs_nonneg _
  have law : Q.map (fun σ => B σ y - B σ x) = g.map (√d * ·) := by
    rw [(increment_law hB x y).map_eq, gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    push_cast
    rw [Real.sq_sqrt d0, Real.coe_toNNReal _ d0]
    ring
  have mY : Measurable fun σ => B σ y - B σ x :=
    (value_measurable hB y).sub (value_measurable hB x)
  have mE : MeasurableSet {z : ℝ | a < |z|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have e1 : Q {σ | a < |B σ y - B σ x|} = g {z | a < |√d * z|} := by
    have e : Q.map (fun σ => B σ y - B σ x) {z : ℝ | a < |z|} =
        g.map (√d * ·) {z : ℝ | a < |z|} := by rw [law]
    rw [Measure.map_apply mY mE, Measure.map_apply (by fun_prop) mE] at e
    exact e
  rw [e1]
  calc g {z | a < |√d * z|} ≤ ∫⁻ z, ENNReal.ofReal ((d / a ^ 2) ^ p * z ^ (2 * p)) ∂g := by
        refine (measure_mono fun z hz => ?_).trans (meas_ge_le_lintegral_div
          (f := fun z => ENNReal.ofReal ((d / a ^ 2) ^ p * z ^ (2 * p))) (by fun_prop) one_ne_zero
          ENNReal.one_ne_top |>.trans (by rw [div_one]))
        change 1 ≤ ENNReal.ofReal _
        rw [← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [pow_mul, ← mul_pow]
        refine one_le_pow₀ ?_
        rw [div_mul_eq_mul_div, one_le_div (by positivity)]
        have hz' : a < |√d * z| := hz
        have := pow_le_pow_left₀ ha.le hz'.le 2
        rwa [sq_abs, mul_pow, Real.sq_sqrt d0] at this
    _ = _ := by
        have h0 : 0 ≤ (d / a ^ 2) ^ p := by positivity
        simp only [ENNReal.ofReal_mul h0]
        rw [lintegral_const_mul _ (by fun_prop), mul_comm]

/-- **The oscillation.** -/
theorem oscillation (hB : TwoSidedMotion Q B) {p : ℕ} (hp : 6 ≤ p) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ x l a : ℝ, 0 < l → 0 < a →
      Q {σ | ∃ u ∈ Icc x (x + l), a < |B σ u - B σ x|} ≤
        C * ENNReal.ofReal ((l / a ^ 2) ^ p) := by
  obtain ⟨C, hC, T⟩ := increment_tail hB p
  let r : ℝ := 2 * (8 / 9) ^ p
  have r0 : 0 ≤ r := by positivity
  have r1 : r < 1 := by
    have : (8 / 9 : ℝ) ^ p ≤ (8 / 9) ^ 6 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hp
    have h2 : (8 / 9 : ℝ) ^ 6 < 1 / 2 := by norm_num
    simp only [r]
    linarith
  have geo : ∑' n : ℕ, ENNReal.ofReal r ^ n ≠ ⊤ := by
    rw [ENNReal.tsum_geometric]
    refine ENNReal.inv_ne_top.2 ?_
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ r0]
    exact (ENNReal.ofReal_pos.2 (by linarith)).ne'
  refine ⟨C * ENNReal.ofReal (16 ^ p) * ∑' n : ℕ, ENNReal.ofReal r ^ n,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top) geo, fun x l a hl ha => ?_⟩
  let δ (n : ℕ) : ℝ := a / 4 * (3 / 4) ^ n
  have δ0 (n) : 0 < δ n := by positivity
  have sum (n : ℕ) : ∑ i ∈ Finset.range n, δ i ≤ a := by
    rw [← Finset.mul_sum, geom_sum_eq (by norm_num)]
    have : 0 ≤ (3 / 4 : ℝ) ^ n := by positivity
    have e : a / 4 * (((3 / 4 : ℝ) ^ n - 1) / (3 / 4 - 1)) = a * (1 - (3 / 4) ^ n) := by ring
    rw [e]
    nlinarith
  let E (n : ℕ) (j : Fin (2 ^ n)) : Set S :=
    {σ | δ n < |B σ (x + (j + 1 : ℕ) * (l / 2 ^ n)) - B σ (x + j * (l / 2 ^ n))|}
  have sub : {σ | ∃ u ∈ Icc x (x + l), a < |B σ u - B σ x|} ⊆ ⋃ n, ⋃ j, E n j := by
    rintro σ ⟨u, hu, lt⟩
    by_contra hn
    simp only [E, mem_iUnion, mem_ofPred_eq, not_exists, not_lt] at hn
    have := chain (f := fun v => B σ (x + v))
      ((hB.continuous σ).comp (continuous_const.add continuous_id)) hl (fun n => (δ0 n).le) sum
      (fun n j hj => hn n ⟨j, hj⟩) (u := u - x) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    simp only [add_sub_cancel, add_zero] at this
    exact absurd lt (not_lt.2 this)
  have level (n : ℕ) : Q (⋃ j, E n j) ≤
      C * ENNReal.ofReal (16 ^ p) * ENNReal.ofReal ((l / a ^ 2) ^ p) * ENNReal.ofReal r ^ n := by
    have one (j : Fin (2 ^ n)) : Q (E n j) ≤
        C * ENNReal.ofReal ((l / 2 ^ n / δ n ^ 2) ^ p) := by
      refine (T _ _ _ (δ0 n)).trans (le_of_eq ?_)
      congr 5
      push_cast
      rw [abs_of_nonneg (by
        have : 0 < l / 2 ^ n := by positivity
        linarith)]
      ring
    refine (measure_iUnion_le _).trans ?_
    rw [tsum_fintype]
    refine (Finset.sum_le_sum fun j _ => one j).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_pow r0, mul_assoc C, mul_assoc C, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), mul_left_comm, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    have e : l / 2 ^ n / δ n ^ 2 = 16 * (l / a ^ 2) * (8 / 9) ^ n := by
      have h1 : (8 / 9 : ℝ) ^ n * (2 ^ n * ((3 / 4) ^ n) ^ 2) = 1 := by
        rw [← pow_mul, mul_comm n 2, pow_mul, ← mul_pow, ← mul_pow]
        norm_num
      have h2 : (0 : ℝ) < 2 ^ n * ((3 / 4) ^ n) ^ 2 := by positivity
      rw [eq_div_of_mul_eq h2.ne' h1]
      simp only [δ]
      field_simp
      ring
    rw [e, mul_pow, mul_pow]
    simp only [r]
    push_cast
    rw [mul_pow 2, ← pow_mul, ← pow_mul, mul_comm n p]
    ring
  refine (measure_mono sub).trans ((measure_iUnion_le _).trans
    ((tsum_le_tsum level).trans (le_of_eq ?_)))
  rw [ENNReal.tsum_mul_left]
  ring

end TetrominoDeposition.Goe.Jump
