/-
Le Chen. L:mix-a44, the facts about the scale and the cost that the descent uses. They come
from the power ratios of the scale and from the support lines of L:mix-dual. The last fact is
the size test: the speed A²/l of an age l is small against that of the cutoff age, with a
power as the condition. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Ordinary.Descent
public import TetrominoDeposition.Mix.PathCostTarget
import TetrominoDeposition.Mix.ScoreSticky
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Set Filter

namespace TetrominoDeposition.Mix.Ordinary

open Ages (Diagram)
open Shells.Dual (phi values)
open Shells.Variables (kappa)

universe v

section OneDiagram

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

lemma kappa_nn (p : ℝ) : 0 ≤ kappa X.speed p := by
  obtain ⟨hc, -, he, -⟩ := sticky_speed X
  have h := hc.2 (mem_univ p) (mem_univ (-p)) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul, (he p).1] at h
  rw [show 1/2*p + 1/2*(-p) = 0 by ring] at h
  unfold kappa
  linarith

lemma kappa_neg (p : ℝ) : kappa X.speed (-p) = kappa X.speed p := by
  unfold kappa
  rw [((sticky_speed X).2.2.1 p).1]

lemma kappa_part {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1) (p : ℝ) :
    kappa X.speed (e * p) ≤ e * kappa X.speed p := by
  have h := (sticky_speed X).1.2 (mem_univ p) (mem_univ 0) h0 (sub_nonneg.2 h1) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero] at h
  unfold kappa
  linarith

variable {X}

/-- The scale grows with the age. -/
lemma scale_grows {s t A B : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hA : IsScale X s A)
    (hB : IsScale X t B) : A ≤ B := by
  by_contra hn
  have hlt : B < A := not_le.1 hn
  have hB0 : 0 < B := by linarith [hB.1]
  have hA0 : 0 < A := by linarith
  have h := kappa_part X (div_nonneg hB0.le hA0.le) ((div_le_one hA0).2 hlt.le) (1 / B)
  rw [show B / A * (1 / B) = 1 / A by field_simp] at h
  have e1 : s * kappa X.speed (1 / A) = A := hA.2
  have e2 : t * kappa X.speed (1 / B) = B := hB.2
  have h1 : A ≤ B / A * B := by
    calc A = s * kappa X.speed (1 / A) := e1.symm
      _ ≤ t * (B / A * kappa X.speed (1 / B)) :=
        mul_le_mul hst h (kappa_nn X _) (hs.trans hst)
      _ = B / A * (t * kappa X.speed (1 / B)) := by ring
      _ = _ := by rw [e2]
  rw [div_mul_eq_mul_div, le_div_iff₀ hA0] at h1
  nlinarith

variable {lam : ℝ}

lemma shape_bounded {h : ℝ} (hh : 0 ≤ h) (x : ℝ) :
    BddAbove ((fun p => p * x - h * kappa X.speed p) '' Icc (-lam) lam) := by
  refine ⟨lam * |x|, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  have h1 : p * x ≤ lam * |x| := (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_le.2 hp) (abs_nonneg _))
  have h2 := mul_nonneg hh (kappa_nn X p)
  change p * x - h * kappa X.speed p ≤ _
  linarith

/-- The cost grows with the speed, in either direction. -/
lemma shape_speed (hl : 0 < lam) {v w : ℝ} (h : |v| ≤ |w|) :
    costShape X lam 1 v ≤ costShape X lam 1 w := by
  have ne : (Icc (-lam) lam).Nonempty := ⟨0, by constructor <;> linarith⟩
  refine csSup_le (ne.image _) ?_
  rintro _ ⟨p, hp, rfl⟩
  have h1 : p * v ≤ |p| * |w| := (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _))
  have key : ∀ p', (p' = p ∨ p' = -p) → p' * w = |p| * |w| →
      p * v - 1 * kappa X.speed p ≤ costShape X lam 1 w := by
    intro p' hp' e
    have hk : kappa X.speed p' = kappa X.speed p := by
      rcases hp' with rfl | rfl
      · rfl
      · exact kappa_neg X p
    have hm : p' ∈ Icc (-lam) lam := by
      rcases hp' with rfl | rfl
      · exact hp
      · exact ⟨by linarith [hp.2], by linarith [hp.1]⟩
    have h2 := le_csSup (shape_bounded (X := X) zero_le_one w) (mem_image_of_mem _ hm)
    change p' * w - 1 * kappa X.speed p' ≤ costShape X lam 1 w at h2
    rw [hk, e] at h2
    linarith
  rw [← abs_mul] at key
  rcases abs_choice (p * w) with e | e
  · exact key p (.inl rfl) e.symm
  · exact key (-p) (.inr rfl) (by rw [e]; ring)

lemma shape_scaled {h : ℝ} (hh : 0 < h) (x : ℝ) :
    costShape X lam h x = h * costShape X lam 1 (x / h) := by
  unfold costShape
  rw [← smul_eq_mul, ← Real.sSup_smul_of_nonneg hh.le, ← image_smul, image_image]
  congr 1
  refine image_congr fun p _ => ?_
  simp only [smul_eq_mul]
  field_simp

end OneDiagram

/-- The size test. If l is at least c P^N, then P times the speed of l is below that of ρ. -/
lemma slow_test {b R ρ : ℝ} (hb : b < 1/2) (hR : 1 ≤ R) (hρ : 1 ≤ ρ) : ∃ (c : ℝ) (N : ℕ),
    1 ≤ c ∧ ∀ l A B P : ℝ, 0 < A → 0 < B → ρ ≤ l → 1 ≤ P → A / B ≤ R * (l / ρ) ^ b →
      c * P ^ N ≤ l → P * (A ^ 2 / l) < B ^ 2 / ρ := by
  have hθ : 0 < 1 - 2 * b := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (1 - 2 * b))
  rw [div_lt_iff₀ hθ] at hN
  have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  refine ⟨ρ * (2 * R ^ 2) ^ N, N, one_le_mul_of_one_le_of_one_le hρ (one_le_pow₀ (by linarith)),
    fun l A B P hA hB hl hP h h' => ?_⟩
  have hρ0 : 0 < ρ := by linarith
  have hl0 : 0 < l := by linarith
  have hy : 0 < l / ρ := div_pos hl0 hρ0
  have h1 : 1 ≤ 2 * R ^ 2 * P := one_le_mul_of_one_le_of_one_le (by linarith) hP
  have h2 : (2 * R ^ 2 * P) ^ N ≤ l / ρ := by
    rw [le_div_iff₀' hρ0, mul_pow, ← mul_assoc]
    exact h'
  have h3 : 2 * R ^ 2 * P ≤ (l / ρ) ^ (1 - 2 * b) := by
    calc 2 * R ^ 2 * P = (2 * R ^ 2 * P) ^ (1:ℝ) := (Real.rpow_one _).symm
      _ ≤ (2 * R ^ 2 * P) ^ ((N:ℝ) * (1 - 2 * b)) := Real.rpow_le_rpow_of_exponent_le h1 hN.le
      _ = ((2 * R ^ 2 * P) ^ N) ^ (1 - 2 * b) := by
        rw [Real.rpow_mul (by linarith), Real.rpow_natCast]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) h2 hθ.le
  have h4 : A ≤ R * (l / ρ) ^ b * B := (div_le_iff₀ hB).1 h
  have e : (l / ρ) ^ (1 - 2 * b) * ((l / ρ) ^ b) ^ 2 = l / ρ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le, ← Real.rpow_add hy]
    norm_num
    rw [show 1 - 2 * b + b * 2 = 1 by ring, Real.rpow_one]
  have h5 : A ^ 2 ≤ R ^ 2 * ((l / ρ) ^ b) ^ 2 * B ^ 2 :=
    (pow_le_pow_left₀ hA.le h4 2).trans_eq (by ring)
  have hz : 0 < ((l / ρ) ^ b) ^ 2 := by positivity
  have h6 : 2 * (P * A ^ 2) ≤ l / ρ * B ^ 2 := by
    calc 2 * (P * A ^ 2) ≤ 2 * (P * (R ^ 2 * ((l / ρ) ^ b) ^ 2 * B ^ 2)) := by gcongr
      _ = 2 * R ^ 2 * P * ((l / ρ) ^ b) ^ 2 * B ^ 2 := by ring
      _ ≤ (l / ρ) ^ (1 - 2 * b) * ((l / ρ) ^ b) ^ 2 * B ^ 2 := by gcongr
      _ = _ := by rw [e]
  have h7 : 0 < P * A ^ 2 := by positivity
  rw [← mul_div_assoc, div_lt_iff₀ hl0]
  calc P * A ^ 2 < l / ρ * B ^ 2 := by linarith
    _ = _ := by ring

/-- A ratio J of the durations at which the squares of the scales grow by less than J / B₀. -/
lemma jump_ratio {b : ℝ} (R B₀ : ℝ) (hb : b < 1/2) :
    ∃ J : ℝ, 2 ≤ J ∧ B₀ * (R * J ^ b) ^ 2 ≤ J := by
  have hθ : 0 < 1 - 2 * b := by linarith
  obtain ⟨T, hT⟩ :=
    ((tendsto_rpow_atTop hθ).eventually_ge_atTop (B₀ * R ^ 2)).exists_forall_of_atTop
  refine ⟨max 2 T, le_max_left _ _, ?_⟩
  have h := hT _ (le_max_right 2 T)
  have hJ : 0 < max 2 T := lt_max_of_lt_left two_pos
  have e : (max 2 T) ^ (1 - 2 * b) * ((max 2 T) ^ b) ^ 2 = max 2 T := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hJ.le, ← Real.rpow_add hJ]
    norm_num
    rw [show 1 - 2 * b + b * 2 = 1 by ring, Real.rpow_one]
  calc _ = B₀ * R ^ 2 * ((max 2 T) ^ b) ^ 2 := by ring
    _ ≤ (max 2 T) ^ (1 - 2 * b) * ((max 2 T) ^ b) ^ 2 := by gcongr
    _ = _ := e

/-- What the descent and its start need, for one cutoff age ρ and one slope lam. -/
structure Shaped {S : Type*} [MeasurableSpace S] (X : Diagram S) (A : ℝ → ℝ) (lam ρ : ℝ)
    (B₀ C J t₁ c : ℝ) (m N : ℕ) : Prop where
  frame : Frame A (costShape X lam) B₀ C (A ρ ^ 2 / ρ) J t₁ m
  speed_le : A ρ ^ 2 / ρ ≤ 1
  slope : lam ≤ C
  zero : ∀ x, costShape X lam 0 x = lam * |x|
  cut : ∀ h x, 0 < h → h * cutDual X (A ρ ^ 2 / ρ) lam (x / h) = costShape X lam h x
  dual : ∀ h x, 0 < h → |x| ≤ A ρ ^ 2 / ρ * h → h * phi X.speed (x / h) = costShape X lam h x
  slow : ∀ l P, 1 ≤ P → t₁ ≤ l → c * P ^ N ≤ l → P * (A l ^ 2 / l) < A ρ ^ 2 / ρ

theorem shaped_supply (hs : UniformScale.{v}) (hr : UniformPowerRatio.{v})
    (hl : UniformSupportLines.{v}) : ∃ (B₀ C J r₀ : ℝ) (m : ℕ), 1 ≤ C ∧ 2 ≤ J ∧ 1 ≤ r₀ ∧
      ∀ ρ : ℝ, r₀ ≤ ρ → ∃ (t₁ c : ℝ) (N : ℕ), ρ ≤ t₁ ∧ 1 ≤ c ∧
        ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (A : ℝ → ℝ) (lam : ℝ),
          ScaleFrom X ρ A →
          lam * (A ρ ^ 2 / ρ) - (X.speed lam - X.speed 0) = phi X.speed (A ρ ^ 2 / ρ) →
            Shaped X A lam ρ B₀ C J t₁ c m N := by
  obtain ⟨_, _, s₀, -, -, hs₀, hs⟩ := hs
  obtain ⟨_, b, R, r₁, -, -, hb, hR, hr₁, hr⟩ := hr
  obtain ⟨B₀, C, t₁, m, hB₀, hC, ht₁, -, hl⟩ := hl
  obtain ⟨J, hJ2, hJ⟩ := jump_ratio R B₀ hb
  refine ⟨B₀, C, J, max s₀ (max r₁ t₁), m, hC, hJ2, hs₀.trans (le_max_left _ _), fun ρ hρ => ?_⟩
  obtain ⟨hρs, hρ'⟩ := max_le_iff.1 hρ
  obtain ⟨hρr, hρt⟩ := max_le_iff.1 hρ'
  have hρ1 : 1 ≤ ρ := hs₀.trans hρs
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨c, N, hc, test⟩ := slow_test hb hR hρ1
  refine ⟨max ρ (c * B₀ ^ N), c, N, le_max_left _ _, hc, fun S _ X A lam hA hlam => ?_⟩
  have hAρ := hA ρ le_rfl
  have hAρ0 : 0 < A ρ := by linarith [hAρ.1]
  obtain ⟨⟨h0, hC'⟩, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hl S X ρ (A ρ) lam hρt hAρ hlam
  set Q := A ρ ^ 2 / ρ with hQ
  have one : ∀ l, ρ ≤ l → 1 ≤ A l := fun l h => (hA l h).1
  have slow : ∀ l P, 1 ≤ P → ρ ≤ l → c * P ^ N ≤ l → P * (A l ^ 2 / l) < Q := fun l P hP h h' =>
    test l (A l) (A ρ) P (by linarith [one l h]) hAρ0 h hP
      (hr S X ρ l _ _ hρr h hAρ (hA l h)).2.1 h'
  have near : ∀ h x : ℝ, 0 < h → |x| ≤ Q * h → h * phi X.speed (x / h) = costShape X lam h x :=
    fun h x hh hx => (h2 h x hh hx).2.symm
  have hsq : ∀ {x y z : ℝ}, 0 < y → 0 < x → 0 ≤ z → x / y ≤ Real.sqrt z → x ^ 2 ≤ z * y ^ 2 := by
    intro x y z hy hx hz h
    calc x ^ 2 ≤ (Real.sqrt z * y) ^ 2 := pow_le_pow_left₀ hx.le ((div_le_iff₀ hy).1 h) 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt hz]
  refine ⟨⟨hB₀, hC, hJ2, hρ1.trans (le_max_left _ _), fun l h => one l ((le_max_left _ _).trans h),
    fun h l h' hl' => scale_grows (by linarith [le_max_left ρ (c * B₀ ^ N)]) hl'
      (hA h ((le_max_left _ _).trans h')) (hA l ((le_max_left _ _).trans (h'.trans hl'))),
    ?_, ?_, h5, h6, fun v w h => shape_speed h0 h, fun h x hh => shape_scaled hh x, ?_, ?_, ?_⟩,
    ?_, ?_, h4, ?_, near, fun l P hP h h' => slow l P hP ((le_max_left _ _).trans h) h'⟩
  · intro h l hh hhl
    have k1 := (le_max_left ρ (c * B₀ ^ N)).trans hh
    have k2 := one h k1
    have k3 := one l (k1.trans hhl)
    exact hsq (by linarith) (by linarith) (div_nonneg (by linarith) (by linarith))
      (hr S X h l _ _ (hρr.trans k1) hhl (hA h k1) (hA l (k1.trans hhl))).2.2
  · intro l hh
    have k1 := (le_max_left ρ (c * B₀ ^ N)).trans hh
    have hl0 : 0 < l := by linarith
    have k0 : l ≤ J * l := by nlinarith
    have k2 := one l k1
    have k3 := one (J * l) (k1.trans k0)
    have k4 := (hr S X l (J * l) _ _ (hρr.trans k1) k0 (hA l k1) (hA _ (k1.trans k0))).2.1
    rw [mul_div_cancel_right₀ _ hl0.ne', div_le_iff₀ (by linarith)] at k4
    calc B₀ * A (J * l) ^ 2 ≤ B₀ * (R * J ^ b * A l) ^ 2 := by gcongr
      _ = B₀ * (R * J ^ b) ^ 2 * A l ^ 2 := by ring
      _ ≤ _ := by gcongr
  · intro v hv
    obtain ⟨⟨p, hp⟩, half⟩ := h8 v hv
    have half := half p (Eventually.of_forall hp)
    refine ⟨p, fun h x hh => ?_⟩
    have pos : ∀ k : ℝ, 0 < k → k * costShape X lam 1 v + p * (x - k * v) ≤ costShape X lam k x ∧
        (B₀ * |v| ≤ |x| / k →
          k * costShape X lam 1 v + p * (x - k * v) ≤ costShape X lam k x / 2) := by
      intro k hk
      have e : k * costShape X lam 1 v + p * (x - k * v) =
          k * (costShape X lam 1 v + p * (x / k - v)) := by field_simp
      rw [e, shape_scaled hk x]
      refine ⟨mul_le_mul_of_nonneg_left (half (x / k)).1 hk.le, fun far => ?_⟩
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ((half (x / k)).2 ?_) hk.le
      rwa [abs_div, abs_of_pos hk]
    refine ⟨?_, fun hh' => (pos h hh').2⟩
    rcases hh.lt_or_eq with hh | rfl
    · exact (pos h hh).1
    · -- the limit of the lines at small durations
      by_contra hn
      rw [zero_mul, zero_mul, sub_zero, zero_add, not_le] at hn
      set g := kappa X.speed lam - costShape X lam 1 v + p * v
      set d := p * x - costShape X lam 0 x with hd
      have hd0 : 0 < d := by linarith
      have hk : 0 < d / (|g| + 1) := by positivity
      have k1 := (pos _ hk).1
      have k2 := (le_abs_self _).trans (h7 (d / (|g| + 1)) 0 x x hk.le le_rfl)
      rw [sub_self, abs_zero, mul_zero, add_zero, sub_zero, abs_of_pos hk] at k2
      have k3 : d ≤ d / (|g| + 1) * g := by
        change d ≤ d / (|g| + 1) * (kappa X.speed lam - costShape X lam 1 v + p * v)
        rw [hd] at k1 k2 ⊢
        linarith
      have k4 : d / (|g| + 1) * g < d / (|g| + 1) * (|g| + 1) :=
        mul_lt_mul_of_pos_left (by linarith [le_abs_self g]) hk
      rw [div_mul_cancel₀ _ (by positivity)] at k4
      linarith
  · intro l x hl' hx
    obtain ⟨k1, k2⟩ := max_le_iff.1 hl'
    exact (h9 l (A l) (hρt.trans k1) (hA l k1) (slow l B₀ (by linarith) k1 k2) x).1 hx
  · intro l x hl' hx
    obtain ⟨k1, k2⟩ := max_le_iff.1 hl'
    have hl0 : 0 < l := by linarith
    have k3 : |x| ≤ Q * l := by
      rw [← div_le_iff₀ hl0]
      have : 0 ≤ |x| / l := by positivity
      nlinarith
    rw [← near l x hl0 k3]
    exact (h9 l (A l) (hρt.trans k1) (hA l k1) (slow l B₀ (by linarith) k1 k2) x).2 hx
  · rw [div_le_one hρ0]
    have := ((hs S X ρ hρs).2 _ hAρ).2
    calc A ρ ^ 2 ≤ Real.sqrt ρ ^ 2 := pow_le_pow_left₀ hAρ0.le this 2
      _ = ρ := Real.sq_sqrt hρ0.le
  · exact hC'.trans (div_le_self (by linarith) hAρ.1)
  · intro h x hh
    unfold cutDual
    split_ifs with hq
    · refine near h x hh ?_
      rwa [abs_div, abs_of_pos hh, div_le_iff₀ hh] at hq
    · rw [shape_scaled hh, h3 _ (not_le.1 hq).le]
      rfl

end TetrominoDeposition.Mix.Ordinary
