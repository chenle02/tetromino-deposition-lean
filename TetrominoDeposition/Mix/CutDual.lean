/-
Le Chen. The cut dual cost of L:mix-cost, for all fractions 0 < α ≤ 1. It is the greatest
value of p q - (speed p - speed 0) over the slopes |p| ≤ lam. So it is nonnegative, zero at q
= 0 and Lipschitz with the constant lam, and outside a cone it pays for each site and each
unit of sticky length. The constants do not depend on the fraction. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.CostTarget
public import TetrominoDeposition.Mix.ScaleTarget
public import TetrominoDeposition.Mix.PowerRatioTarget
import TetrominoDeposition.Mix.ScoreSticky
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Set Filter

namespace TetrominoDeposition.Mix.Repeated

open Ages (Diagram)
open Shells.Dual (phi values)
open Shells.Variables (kappa)

universe v

variable {S : Type*} [MeasurableSpace S] (X : Diagram S) {qs lam q q' p s A : ℝ}

lemma gap_nonneg (p : ℝ) : 0 ≤ kappa X.speed p := by
  obtain ⟨hc, -, he, -⟩ := sticky_speed X
  have h := hc.2 (mem_univ p) (mem_univ (-p)) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul, (he p).1] at h
  rw [show 1/2*p + 1/2*(-p) = 0 by ring] at h
  unfold kappa
  linarith

lemma gap_half (p : ℝ) : kappa X.speed (p / 2) ≤ kappa X.speed p / 2 := by
  have h := (sticky_speed X).1.2 (mem_univ p) (mem_univ 0) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul, mul_zero, add_zero] at h
  rw [show 1/2*p = p/2 by ring] at h
  unfold kappa
  linarith

lemma gap_abs (p : ℝ) : kappa X.speed |p| = kappa X.speed p := by
  unfold kappa
  rcases abs_choice p with h | h <;> rw [h]
  rw [((sticky_speed X).2.2.1 p).1]

/-- The slope lam supports the dual cost at the speed qs. -/
structure Supports (qs lam : ℝ) : Prop where
  pos : 0 < qs
  bounded : ∀ q : ℝ, |q| ≤ qs → BddAbove (values X.speed q)
  touch : lam * qs - (X.speed lam - X.speed 0) = phi X.speed qs

variable {X}

lemma Supports.best (h : Supports X qs lam) (p : ℝ) :
    p * qs - kappa X.speed p ≤ lam * qs - kappa X.speed lam := by
  have h1 := le_csSup (h.bounded qs (abs_of_pos h.pos).le) (mem_range_self p)
  have h2 : lam * qs - kappa X.speed lam = phi X.speed qs := h.touch
  rw [h2]
  exact h1

lemma Supports.lam_nonneg (h : Supports X qs lam) : 0 ≤ lam := by
  have h1 := h.best 0
  have h2 := gap_nonneg X lam
  have h3 : kappa X.speed 0 = 0 := sub_self _
  rw [h3] at h1
  exact nonneg_of_mul_nonneg_left (by linarith : 0 ≤ lam * qs) h.pos

/-- Every slope up to lam gives a lower bound. -/
lemma Supports.ge (h : Supports X qs lam) (hp : |p| ≤ lam) (q : ℝ) :
    p * q - kappa X.speed p ≤ cutDual X qs lam q := by
  unfold cutDual
  split_ifs with hq
  · exact le_csSup (h.bounded q hq) (mem_range_self p)
  · have h1 := h.best |p|
    rw [gap_abs] at h1
    have h2 : p * q ≤ |p| * |q| := (le_abs_self _).trans (abs_mul _ _).le
    have h3 := mul_nonneg (sub_nonneg.2 hp) (sub_nonneg.2 (not_le.1 hq).le)
    change _ ≤ lam * |q| - kappa X.speed lam
    linarith

/-- An upper bound for the slopes up to lam bounds the cut dual cost. -/
lemma Supports.le (h : Supports X qs lam) {c : ℝ}
    (hc : ∀ p, |p| ≤ lam → p * q - kappa X.speed p ≤ c) : cutDual X qs lam q ≤ c := by
  have h0 := h.lam_nonneg
  have top : lam * |q| - kappa X.speed lam ≤ c := by
    rcases abs_choice q with e | e
    · rw [e]; exact hc lam (abs_of_nonneg h0).le
    · have := hc (-lam) (by rw [abs_neg, abs_of_nonneg h0])
      rw [← gap_abs X (-lam), abs_neg, gap_abs] at this
      rw [e]; linarith
  unfold cutDual
  split_ifs with hq
  · refine csSup_le (range_nonempty _) ?_
    rintro _ ⟨p, rfl⟩
    change p * q - kappa X.speed p ≤ c
    rcases le_or_gt |p| lam with hp | hp
    · exact hc p hp
    · have h1 := h.best |p|
      rw [gap_abs] at h1
      have h2 : p * q ≤ |p| * |q| := (le_abs_self _).trans (abs_mul _ _).le
      have h3 := mul_nonneg (sub_nonneg.2 hp.le) (sub_nonneg.2 hq)
      linarith
  · exact top

/-- **The cut dual cost is nonnegative.** -/
theorem Supports.nonneg (h : Supports X qs lam) (q : ℝ) : 0 ≤ cutDual X qs lam q := by
  have := h.ge (p := 0) (by rw [abs_zero]; exact h.lam_nonneg) q
  rwa [zero_mul, show kappa X.speed 0 = 0 from sub_self _, sub_zero] at this

lemma Supports.zero (h : Supports X qs lam) : cutDual X qs lam 0 = 0 :=
  le_antisymm (h.le fun p _ => by linarith [gap_nonneg X p]) (h.nonneg 0)

lemma Supports.lip (h : Supports X qs lam) (q q' : ℝ) :
    cutDual X qs lam q ≤ cutDual X qs lam q' + lam * |q - q'| := by
  refine h.le fun p hp => ?_
  have h1 := h.ge hp q'
  have h2 : p * (q - q') ≤ lam * |q - q'| := (le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hp (abs_nonneg _))
  linarith

/-- The supporting slope is bounded when the cone is narrow. -/
lemma Supports.lam_le (h : Supports X qs lam) (hq : qs ≤ 1/2) :
    lam ≤ 2 * (1 + 8 * (Real.exp 1 + 1)) := by
  have h0 := h.lam_nonneg
  have h1 := h.best 0
  rw [show kappa X.speed 0 = 0 from sub_self _] at h1
  have h2 := ((sticky_speed X).2.2.1 lam).2
  have h3 := (sticky_speed X).2.2.2
  rw [abs_of_nonneg h0] at h2
  have h4 := mul_le_mul_of_nonneg_left hq h0
  unfold kappa at h1
  linarith

/-- Above twice the speed A²/s of one age the cut dual cost is of the order |q|/A. -/
lemma Supports.steep (h : Supports X qs lam) (hs : 0 < s) (hA : IsScale X s A)
    (hqs : 2 * (A ^ 2 / s) ≤ qs) (hq : 2 * (A ^ 2 / s) ≤ |q|) :
    |q| / (4 * A) ≤ cutDual X qs lam q := by
  have hA0 : 0 < A := by linarith [hA.1]
  have e : kappa X.speed (1 / A) = A / s := by
    rw [eq_div_iff hs.ne', mul_comm]; exact hA.2
  have half : kappa X.speed (1 / A / 2) ≤ A / s / 2 := e ▸ gap_half X (1 / A)
  have big : ∀ r : ℝ, 2 * (A ^ 2 / s) ≤ r → A / s / 2 ≤ r / (4 * A) := fun r hr => by
    refine (le_of_eq ?_).trans (div_le_div_of_nonneg_right hr (by positivity))
    field_simp
    ring
  have split : ∀ r : ℝ, 1 / A / 2 * r = r / (4 * A) + r / (4 * A) := fun r => by
    field_simp
    ring
  have hp0 : 0 ≤ 1 / A / 2 := by positivity
  -- the slope 1/(2A) is admitted
  have adm : 1 / A / 2 ≤ lam := by
    by_contra hn
    have h2 := big qs hqs
    have h3 := gap_nonneg X lam
    -- the slope 1/A alone gives more than a slope below 1/(2A) can give
    have h4 := h.best (1 / A)
    rw [e] at h4
    have h5 : A / s ≤ qs / (2 * A) := by
      have : qs / (2 * A) = 2 * (qs / (4 * A)) := by field_simp; ring
      rw [this]; linarith
    have h6 : 1 / A * qs = qs / (2 * A) + 1 / A / 2 * qs := by field_simp; ring
    have h7 := mul_lt_mul_of_pos_right (not_le.1 hn) h.pos
    linarith
  have h1 : 1 / A / 2 * |q| - kappa X.speed (1 / A / 2) ≤ cutDual X qs lam q := by
    rcases abs_choice q with g | g
    · rw [g]; exact h.ge (by rwa [abs_of_nonneg hp0]) q
    · have := h.ge (p := -(1 / A / 2)) (by rwa [abs_neg, abs_of_nonneg hp0]) q
      rw [← gap_abs X (-(1 / A / 2)), abs_neg, gap_abs] at this
      rw [g]; linarith
  rw [split] at h1
  have h2 := big |q| hq
  linarith

/-- The speed A²/s of a later age is small, at all fractions together. -/
theorem slow_later (hr : UniformPowerRatio.{v}) : ∃ r₀ : ℝ, 1 ≤ r₀ ∧ ∀ ξ : ℝ, 0 < ξ →
    ∃ M : ℝ, 1 ≤ M ∧ ∀ ρ : ℝ, r₀ ≤ ρ → ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S)
      (l A B : ℝ), M * ρ ≤ l → IsScale X l A → IsScale X ρ B → A ^ 2 / l ≤ ξ * (B ^ 2 / ρ) := by
  obtain ⟨_, b, R, r₀, -, -, hb, hR, hr₀, hr⟩ := hr
  refine ⟨r₀, hr₀, fun ξ hξ => ?_⟩
  have hR2 : 0 < R ^ 2 := by positivity
  obtain ⟨T, hT⟩ := ((tendsto_rpow_neg_atTop (show 0 < 1 - 2 * b by linarith)).eventually
    (gt_mem_nhds (div_pos hξ hR2))).exists_forall_of_atTop
  refine ⟨max 1 T, le_max_left _ _, fun ρ hρ S _ X l A B hl hA hB => ?_⟩
  have hρ0 : 0 < ρ := by linarith
  have hB0 : 0 < B := by linarith [hB.1]
  have hA0 : 0 < A := by linarith [hA.1]
  have hy1 : max 1 T ≤ l / ρ := (le_div_iff₀ hρ0).2 hl
  have hρl : ρ ≤ l := (one_le_div hρ0).1 ((le_max_left _ _).trans hy1)
  have hl0 : 0 < l := hρ0.trans_le hρl
  have hy : 0 < l / ρ := div_pos hl0 hρ0
  have h3 := (hT (l / ρ) ((le_max_right _ _).trans hy1)).le
  have h4 : A ≤ R * (l / ρ) ^ b * B := (div_le_iff₀ hB0).1 (hr S X ρ l B A hρ hρl hB hA).2.1
  have pw : ((l / ρ) ^ b) ^ 2 = l / ρ * (l / ρ) ^ (-(1 - 2 * b)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]
    nth_rewrite 2 [← Real.rpow_one (l / ρ)]
    rw [← Real.rpow_add hy]
    congr 1
    push_cast
    ring
  have h6 : R ^ 2 * (l / ρ) ^ (-(1 - 2 * b)) ≤ ξ := by
    rwa [le_div_iff₀' hR2] at h3
  calc A ^ 2 / l ≤ (R * (l / ρ) ^ b * B) ^ 2 / l :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hA0.le h4 2) hl0.le
    _ = R ^ 2 * (l / ρ) ^ (-(1 - 2 * b)) * (B ^ 2 / ρ) := by
        rw [mul_pow, mul_pow, pw]; field_simp
    _ ≤ ξ * (B ^ 2 / ρ) := mul_le_mul_of_nonneg_right h6 (by positivity)

/-- **The price outside the cone, uniform in the fraction.** For a large age rs the cone of speed
qs = A(rs)²/rs is narrow but not trivial, and one β serves all fractions and all supporting
slopes. -/
theorem cone_price (hs : UniformScale.{v}) (hr : UniformPowerRatio.{v}) :
    ∃ r₁ : ℝ, 1 ≤ r₁ ∧ ∀ rs : ℝ, r₁ ≤ rs → ∃ β : ℝ, 0 < β ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (A lam : ℝ), IsScale X rs A →
        1 / rs ≤ A ^ 2 / rs ∧ A ^ 2 / rs ≤ 1/2 ∧ (Supports X (A ^ 2 / rs) lam →
          ∀ q : ℝ, A ^ 2 / rs / 4 ≤ |q| → 4 * β * (1 + |q|) ≤ cutDual X (A ^ 2 / rs) lam q) := by
  obtain ⟨_, _, s₀, -, -, hs₀, hs⟩ := hs
  obtain ⟨r₀, hr₀, slow⟩ := slow_later hr
  obtain ⟨M, hM, narrow⟩ := slow (1/2) (by norm_num)
  obtain ⟨M', hM', later⟩ := slow (1/8) (by norm_num)
  set ρ := max s₀ r₀ with hρ
  have h1ρ : 1 ≤ ρ := hs₀.trans (le_max_left _ _)
  have hρM : ρ ≤ M * ρ := le_mul_of_one_le_left (by linarith) hM
  refine ⟨M * ρ, h1ρ.trans hρM, fun rs hrs => ?_⟩
  have hr1 : 1 ≤ rs := (h1ρ.trans hρM).trans hrs
  have hr0 : 0 < rs := by linarith
  have hrρ : ρ ≤ rs := hρM.trans hrs
  have hrt : rs ≤ M' * rs := le_mul_of_one_le_left hr0.le hM'
  have ht0 : 0 < M' * rs := hr0.trans_le hrt
  have hw : 0 < Real.sqrt (M' * rs) := Real.sqrt_pos.2 ht0
  refine ⟨1 / (16 * Real.sqrt (M' * rs) * (1 + 4 * rs)), by positivity, ?_⟩
  intro S _ X A lam hA
  have hA2 : (1:ℝ) ≤ A ^ 2 := one_le_pow₀ hA.1
  have low : 1 / rs ≤ A ^ 2 / rs := div_le_div_of_nonneg_right hA2 hr0.le
  refine ⟨low, ?_, fun h q hq => ?_⟩
  · obtain ⟨B, hB, -⟩ := (hs S X ρ (le_max_left _ _)).1
    have h1 := (hs S X ρ (le_max_left _ _)).2 B hB
    have h2 : B ^ 2 / ρ ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact (Real.le_sqrt (by linarith [hB.1]) (by linarith)).1 h1.2
    have := narrow ρ (le_max_right _ _) S X rs A B hrs hA hB
    linarith
  · obtain ⟨B, hB, -⟩ := (hs S X (M' * rs) ((le_max_left _ _).trans (hrρ.trans hrt))).1
    have h1 := ((hs S X (M' * rs) ((le_max_left _ _).trans (hrρ.trans hrt))).2 B hB).2
    have h2 := later rs ((le_max_right _ _).trans hrρ) S X (M' * rs) B A le_rfl hB hA
    have hB0 : 0 < B := by linarith [hB.1]
    have hp := h.pos
    have h3 := h.steep ht0 hB (by linarith) (by linarith : 2 * (B ^ 2 / (M' * rs)) ≤ |q|)
    refine le_trans ?_ h3
    -- |q| is at least 1/(4 rs)
    have h4 : 1 ≤ 4 * rs * |q| := by
      have : 1 / rs / 4 ≤ |q| := (div_le_div_of_nonneg_right low (by norm_num)).trans hq
      rw [div_div, div_le_iff₀ (by positivity)] at this
      linarith
    have h5 : 1 + |q| ≤ (1 + 4 * rs) * |q| := by linarith
    have h6 : 4 * (1 / (16 * Real.sqrt (M' * rs) * (1 + 4 * rs))) * (1 + |q|) ≤
        |q| / (4 * Real.sqrt (M' * rs)) := by
      refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans_eq ?_
      field_simp
      ring
    exact h6.trans (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by linarith))

end TetrominoDeposition.Mix.Repeated
