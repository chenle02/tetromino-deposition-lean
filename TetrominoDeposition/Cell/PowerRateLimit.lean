/-
Le Chen. The rate of a family of gain probabilities, as real analysis: from positivity,
monotonicity in the gain, the concatenation inequality and an ordinary stretch, the costs have
a limit which is their infimum, and the limit is nondecreasing, convex, and zero at gains at
most zero. Book, Chapter 15.
-/
module

public import Mathlib.Analysis.Subadditive
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology

namespace TetrominoDeposition.Cell.Rate

/-- What the proof uses of the probabilities p b m of a gain of at least b per
unit time over m units, for every real b: they are positive and at most one,
nonincreasing in b; two stretches concatenate; and a small loss per unit time
has probability at least one half over all long times. -/
structure Gains (p : ℝ → ℕ → ℝ) : Prop where
  pos : ∀ b m, 1 ≤ m → 0 < p b m
  le_one : ∀ b m, p b m ≤ 1
  anti : ∀ b b' m, b ≤ b' → p b' m ≤ p b m
  cat : ∀ b b' (m m' : ℕ), 1 ≤ m → 1 ≤ m' →
    p b m * p b' m' ≤ p ((b * m + b' * m') / (m + m')) (m + m')
  ord : ∀ e, 0 < e → ∀ᶠ m : ℕ in atTop, 1 / 2 ≤ p (-e) m

/-- The cost per unit time. -/
def costOf (p : ℝ → ℕ → ℝ) (b : ℝ) (m : ℕ) : ℝ := -(Real.log (p b m) / m)

/-- The rate: the infimum of the costs over the integer times m ≥ 1. -/
def rateOf (p : ℝ → ℕ → ℝ) (b : ℝ) : ℝ := sInf ((fun m : ℕ => costOf p b m) '' {m | 1 ≤ m})

variable {p : ℝ → ℕ → ℝ}

namespace Gains

lemma cost_nonneg (h : Gains p) (b : ℝ) {m : ℕ} (hm : 1 ≤ m) : 0 ≤ costOf p b m := by
  have hl := Real.log_nonpos (h.pos b m hm).le (h.le_one b m)
  have hm' : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  unfold costOf
  rw [neg_nonneg]
  exact div_nonpos_of_nonpos_of_nonneg hl hm'

lemma cost_mono (h : Gains p) {b b' : ℝ} (hb : b ≤ b') {m : ℕ} (hm : 1 ≤ m) :
    costOf p b m ≤ costOf p b' m := by
  have hl := Real.log_le_log (h.pos b' m hm) (h.anti b b' m hb)
  unfold costOf
  rw [neg_le_neg_iff]
  exact div_le_div_of_nonneg_right hl (Nat.cast_nonneg m)

lemma subadd (h : Gains p) (b : ℝ) :
    Subadditive (fun m : ℕ => if m = 0 then 0 else -Real.log (p b m)) := by
  intro m n
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  have hmn : m + n ≠ 0 := by omega
  simp only [hm, hn, hmn, ↓reduceIte]
  have hc := h.cat b b m n (by omega) (by omega)
  have e : (b * m + b * n) / ((m : ℝ) + n) = b := by
    have : (m : ℝ) + n ≠ 0 := by exact_mod_cast hmn
    field_simp
  rw [e] at hc
  have h1 := h.pos b m (by omega)
  have h2 := h.pos b n (by omega)
  have hl := Real.log_le_log (mul_pos h1 h2) hc
  rw [Real.log_mul h1.ne' h2.ne'] at hl
  linarith

/-- The infimum of the costs is their limit. -/
lemma limit (h : Gains p) (b : ℝ) :
    IsGLB ((fun m : ℕ => costOf p b m) '' {m | 1 ≤ m}) (rateOf p b) ∧
      Tendsto (fun m : ℕ => costOf p b m) atTop (𝓝 (rateOf p b)) := by
  have hu : ∀ m : ℕ, 1 ≤ m →
      (if m = 0 then 0 else -Real.log (p b m)) / (m : ℝ) = costOf p b m := by
    intro m hm
    rw [ite_eq_right (by omega), costOf, neg_div]
  have bdd : BddBelow (range fun n : ℕ => (if n = 0 then 0 else -Real.log (p b n)) / (n : ℝ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    · change 0 ≤ (if n = 0 then 0 else -Real.log (p b n)) / (n : ℝ)
      rw [hu n hn]
      exact h.cost_nonneg b hn
  have e : (fun m : ℕ => costOf p b m) '' {m | 1 ≤ m} =
      (fun n : ℕ => (if n = 0 then 0 else -Real.log (p b n)) / (n : ℝ)) '' Ici 1 :=
    Set.image_congr fun m hm => (hu m hm).symm
  have hl : (h.subadd b).lim = rateOf p b := by
    unfold Subadditive.lim rateOf
    rw [e]
  refine ⟨?_, ?_⟩
  · exact isGLB_csInf ⟨_, 1, show (1 : ℕ) ≤ 1 from le_rfl, rfl⟩
      ⟨0, by rintro _ ⟨m, hm, rfl⟩; exact h.cost_nonneg b hm⟩
  · have ht := (h.subadd b).tendsto_lim bdd
    rw [hl] at ht
    exact ht.congr' (eventually_atTop.mpr ⟨1, fun m hm => hu m hm⟩)

lemma rate_mono (h : Gains p) : Monotone (rateOf p) := fun b b' hb =>
  le_of_tendsto_of_tendsto (h.limit b).2 (h.limit b').2
    (eventually_atTop.mpr ⟨1, fun _ hm => h.cost_mono hb hm⟩)

lemma rate_nonneg (h : Gains p) (b : ℝ) : 0 ≤ rateOf p b :=
  ge_of_tendsto (h.limit b).2 (eventually_atTop.mpr ⟨1, fun _ hm => h.cost_nonneg b hm⟩)

/-- A loss has rate zero. -/
lemma rate_neg (h : Gains p) {b : ℝ} (hb : b < 0) : rateOf p b = 0 := by
  have ev := h.ord (-b) (neg_pos.mpr hb)
  rw [neg_neg] at ev
  have h2 : Tendsto (fun m : ℕ => costOf p b m) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2)) ?_ ?_
    · exact eventually_atTop.mpr ⟨1, fun m hm => h.cost_nonneg b hm⟩
    · filter_upwards [ev] with m hm
      unfold costOf
      rw [← neg_div]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg m)
      have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hm
      rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv] at hl
      linarith
  exact tendsto_nhds_unique (h.limit b).2 h2

/-- Convexity at weights in a ratio of integer times. -/
lemma rate_cat (h : Gains p) (b b' : ℝ) {m m' : ℕ} (hm : 1 ≤ m) (hm' : 1 ≤ m') :
    rateOf p ((b * m + b' * m') / (m + m')) ≤
      (m / (m + m')) * rateOf p b + (m' / (m + m')) * rateOf p b' := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hmr' : (0 : ℝ) < m' := by exact_mod_cast hm'
  have sub : ∀ j : ℕ, 1 ≤ j → Tendsto (fun k : ℕ => (k + 1) * j) atTop atTop := fun j hj =>
    tendsto_atTop_mono (fun k => (Nat.le_succ k).trans (Nat.le_mul_of_pos_right _ hj)) tendsto_id
  have t0 := (h.limit ((b * m + b' * m') / (m + m'))).2.comp (sub (m + m') (by omega))
  have t1 := (h.limit b).2.comp (sub m hm)
  have t2 := (h.limit b').2.comp (sub m' hm')
  refine le_of_tendsto_of_tendsto' t0
    ((t1.const_mul ((m : ℝ) / (m + m'))).add (t2.const_mul ((m' : ℝ) / (m + m')))) fun k => ?_
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have p1 := h.pos b ((k + 1) * m) (Nat.mul_pos k.succ_pos hm)
  have p2 := h.pos b' ((k + 1) * m') (Nat.mul_pos k.succ_pos hm')
  have hc := h.cat b b' ((k + 1) * m) ((k + 1) * m') (Nat.mul_pos k.succ_pos hm)
    (Nat.mul_pos k.succ_pos hm')
  have ex : (b * (((k + 1) * m : ℕ) : ℝ) + b' * (((k + 1) * m' : ℕ) : ℝ)) /
      ((((k + 1) * m : ℕ) : ℝ) + (((k + 1) * m' : ℕ) : ℝ)) = (b * m + b' * m') / (m + m') := by
    push_cast
    rw [div_eq_div_iff (by positivity) (by positivity)]
    ring
  rw [ex, show (k + 1) * m + (k + 1) * m' = (k + 1) * (m + m') by ring] at hc
  have hl := Real.log_le_log (mul_pos p1 p2) hc
  rw [Real.log_mul p1.ne' p2.ne'] at hl
  simp only [Function.comp_apply, costOf]
  push_cast
  have e2 : (m : ℝ) / (m + m') * -(Real.log (p b ((k + 1) * m)) / ((k + 1) * m)) +
      (m' : ℝ) / (m + m') * -(Real.log (p b' ((k + 1) * m')) / ((k + 1) * m')) =
        -((Real.log (p b ((k + 1) * m)) + Real.log (p b' ((k + 1) * m'))) /
          (((k : ℝ) + 1) * (m + m'))) := by
    field_simp
    ring
  rw [e2, neg_le_neg_iff]
  exact div_le_div_of_nonneg_right hl (by positivity)

/-- A fraction of integers between two numbers of the unit interval. -/
lemma frac_between {θ β : ℝ} (h0 : 0 ≤ θ) (hθ : θ < β) (hβ : β ≤ 1) :
    ∃ m m' : ℕ, 1 ≤ m ∧ 1 ≤ m' ∧ θ < (m' : ℝ) / (m + m') ∧ (m' : ℝ) / (m + m') < β := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (β - θ))
  have hd : 0 < β - θ := sub_pos.mpr hθ
  have hn0 : (0 : ℝ) < n := (one_div_pos.mpr hd).trans hn
  have hn1 : 1 / (n : ℝ) < β - θ := by
    rw [div_lt_iff₀ hn0]
    rw [div_lt_iff₀ hd] at hn
    linarith [mul_comm (n : ℝ) (β - θ)]
  set k := ⌊θ * n⌋₊ + 1 with hk
  have k1 : θ * n < k := by rw [hk]; push_cast; exact Nat.lt_floor_add_one _
  have k2 : (k : ℝ) ≤ θ * n + 1 := by
    rw [hk]; push_cast; linarith [Nat.floor_le (mul_nonneg h0 hn0.le)]
  have f1 : θ < (k : ℝ) / n := by rw [lt_div_iff₀ hn0]; exact k1
  have f2 : (k : ℝ) / n < β := by
    have : (k : ℝ) / n ≤ θ + 1 / n := by
      rw [div_le_iff₀ hn0]
      have : (θ + 1 / n) * n = θ * n + 1 := by field_simp
      linarith
    linarith
  have kn : k < n := by
    have : (k : ℝ) / n < 1 := f2.trans_le hβ
    rw [div_lt_one hn0] at this
    exact_mod_cast this
  refine ⟨n - k, k, by omega, by omega, ?_, ?_⟩ <;>
  · have e : ((n - k : ℕ) : ℝ) + k = n := by
      rw [Nat.cast_sub kn.le]; ring
    rw [e]
    assumption

/-- Convexity between two ordered gains. -/
lemma rate_between (h : Gains p) {x y : ℝ} (hxy : x ≤ y) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    rateOf p ((1 - θ) * x + θ * y) ≤ (1 - θ) * rateOf p x + θ * rateOf p y := by
  rcases h1.eq_or_lt with rfl | h1
  · simp
  have hD : 0 ≤ rateOf p y - rateOf p x := sub_nonneg.mpr (h.rate_mono hxy)
  by_contra hc
  rw [not_le] at hc
  -- the bound at every fraction above θ
  have key : ∀ m m' : ℕ, 1 ≤ m → 1 ≤ m' → θ < (m' : ℝ) / (m + m') →
      rateOf p ((1 - θ) * x + θ * y) ≤
        rateOf p x + (m' : ℝ) / (m + m') * (rateOf p y - rateOf p x) := by
    intro m m' hm hm' hθ
    have hmr : (0 : ℝ) < m := by exact_mod_cast hm
    have hmr' : (0 : ℝ) < m' := by exact_mod_cast hm'
    have e : (x * m + y * m') / (m + m') = x + (m' : ℝ) / (m + m') * (y - x) := by
      field_simp
      ring
    have hle : (1 - θ) * x + θ * y ≤ (x * m + y * m') / (m + m') := by
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_right hθ.le (sub_nonneg.mpr hxy)]
    refine (h.rate_mono hle).trans ((h.rate_cat x y hm hm').trans (le_of_eq ?_))
    field_simp
    ring
  have gap : 0 < rateOf p ((1 - θ) * x + θ * y) - rateOf p x -
      θ * (rateOf p y - rateOf p x) := by nlinarith
  generalize rateOf p ((1 - θ) * x + θ * y) = A at key gap
  generalize rateOf p y - rateOf p x = D at hD key gap
  have hD1 : 0 < D + 1 := by linarith
  obtain ⟨m, m', hm, hm', f1, f2⟩ := frac_between h0
    (show θ < min 1 (θ + (A - rateOf p x - θ * D) / (D + 1)) from
      lt_min h1 (by have := div_pos gap hD1; linarith)) (min_le_left _ _)
  have k := key m m' hm hm' f1
  have f3 : (m' : ℝ) / (m + m') - θ < (A - rateOf p x - θ * D) / (D + 1) := by
    linarith [f2.trans_le (min_le_right _ _)]
  rw [lt_div_iff₀ hD1] at f3
  nlinarith [mul_nonneg (sub_nonneg.mpr f1.le) hD]

lemma rate_convex (h : Gains p) : ConvexOn ℝ univ (rateOf p) := by
  refine ⟨convex_univ, fun x _ y _ a c ha hc hac => ?_⟩
  simp only [smul_eq_mul]
  rcases le_total x y with hxy | hxy
  · have hb := h.rate_between hxy hc (by linarith)
    rw [show (1 : ℝ) - c = a by linarith] at hb
    exact hb
  · have hb := h.rate_between hxy ha (by linarith)
    rw [show (1 : ℝ) - a = c by linarith] at hb
    rw [add_comm (a * x), add_comm (a * rateOf p x)]
    exact hb

/-- The rate vanishes at zero: it is convex, nonnegative, and zero at losses. -/
lemma rate_zero (h : Gains p) : rateOf p 0 = 0 := by
  refine le_antisymm ?_ (h.rate_nonneg 0)
  by_contra hc
  rw [not_le] at hc
  have h1 : 0 < rateOf p 1 := hc.trans_le (h.rate_mono zero_le_one)
  have h01 : rateOf p 0 ≤ rateOf p 1 := h.rate_mono zero_le_one
  obtain ⟨e, he⟩ : ∃ e, e = rateOf p 0 / (2 * rateOf p 1) := ⟨_, rfl⟩
  have e0 : 0 < e := by rw [he]; positivity
  have e1 : e ≤ 1 / 2 := by
    rw [he, div_le_iff₀ (by positivity)]
    linarith
  have a1 := h.rate_between (x := -e) (y := e) (by linarith) (θ := 1 / 2) (by norm_num)
    (by norm_num)
  rw [show (1 - 1 / 2 : ℝ) * -e + 1 / 2 * e = 0 by ring, h.rate_neg (neg_lt_zero.mpr e0)] at a1
  have a2 := h.rate_between (x := 0) (y := 1) zero_le_one e0.le (by linarith)
  rw [show (1 - e) * 0 + e * 1 = e by ring] at a2
  have he' : e * rateOf p 1 = rateOf p 0 / 2 := by
    rw [he]
    field_simp
  nlinarith [mul_nonneg e0.le hc.le]

lemma rate_nonpos (h : Gains p) {b : ℝ} (hb : b ≤ 0) : rateOf p b = 0 := by
  rcases hb.eq_or_lt with rfl | hb
  · exact h.rate_zero
  · exact h.rate_neg hb

end Gains

end TetrominoDeposition.Cell.Rate
