/-
Le Chen. Proof of L:mix-a35, first part: the stages of a path towards one
point, with constants common to all fractions. The ages are sticky. The walk is that of the
fixed-fraction proof, with the width A² and the cost unit A / d kept apart. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Joins.Steering
public import TetrominoDeposition.Ring.Join.OnePair
import TetrominoDeposition.Speed.RandomSlopeZero
import TetrominoDeposition.Speed.StrictSpeedClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal NNReal

namespace TetrominoDeposition.Mix.Joins

open Graphical Cell Ring.Join
open Ages (Diagram)

universe v

/-! ### The scale of a diagram -/

section Scale

variable {S : Type v} [MeasurableSpace S] {X : Diagram S}

/-- The scale grows with the age, since the gain of the speed is convex with its minimum at 0. -/
lemma scale_mono {s t A B : ℝ} (hs : 0 < s) (hst : s ≤ t) (ha : IsScale X s A)
    (hb : IsScale X t B) : A ≤ B := by
  by_contra! h
  have hB : 0 < B := one_pos.trans_le hb.1
  have hA : 0 < A := hB.trans h
  have h1 : B/A ≤ 1 := (div_le_one hA).2 h.le
  have hc := (Speed.speed_convex X).2 (mem_univ 0) (mem_univ (1/B))
    (show 0 ≤ 1 - B/A from sub_nonneg.2 h1) (show 0 ≤ B/A by positivity) (by ring)
  have e : (1 - B/A) • (0:ℝ) + (B/A) • (1/B) = 1/A := by simp only [smul_eq_mul]; field_simp; ring
  rw [e] at hc
  simp only [smul_eq_mul] at hc
  have hg := Speed.speed_gain X (one_div_pos.2 hB)
  have h2 : X.speed (1/A) - X.speed 0 ≤ X.speed (1/B) - X.speed 0 := by nlinarith
  have h3 := mul_le_mul hst h2 (sub_nonneg.2 (Speed.speed_gain X (one_div_pos.2 hA)).le)
    (hs.le.trans hst)
  rw [ha.2, hb.2] at h3
  exact absurd h (not_lt.2 h3)

end Scale

/-- E:mix-43 in the form of the fixed-fraction arithmetic. The exponents, R and the first age are
common to all fractions. The scale B of a diagram is a function of the sticky age. -/
lemma sticky_ratios (hs : UniformScale.{v}) (hr : UniformPowerRatio.{v}) (s₁ : ℝ) :
    ∃ t₀ a b R : ℝ, s₁ ≤ t₀ ∧ 1 ≤ t₀ ∧ 0 < a ∧ a < b ∧ b < 1/2 ∧ 1 ≤ R ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S), ∃ B : ℝ → ℝ, Ratios B t₀ a b R ∧
        ∀ s, t₀ ≤ s → IsScale X s (B s) := by
  obtain ⟨_, _, s₀, _, _, hs₀, h⟩ := hs
  obtain ⟨a, b, R, t₁, ha, hab, hb, hR, ht₁, hr⟩ := hr
  have h1 : 1 ≤ max s₁ (max s₀ t₁) := hs₀.trans ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨max s₁ (max s₀ t₁), a, b, R, le_max_left _ _, h1, ha, hab, hb, hR, fun S _ X => ?_⟩
  have g (s : ℝ) (k : max s₁ (max s₀ t₁) ≤ s) : ∃ A, IsScale X s A :=
    (h S X s (((le_max_left _ _).trans (le_max_right _ _)).trans k)).1.exists
  choose! B hB using g
  exact ⟨B, ⟨h1, ha, hab, hb, hR, fun t ht => one_pos.trans_le (hB t ht).1,
    fun s hs t ht hst => scale_mono (one_pos.trans_le (h1.trans hs)) hst (hB s hs) (hB t ht),
    fun s t hs hst => hr S X s t (B s) (B t)
      (((le_max_right _ _).trans (le_max_right _ _)).trans hs) hst (hB s hs)
      (hB t (hs.trans hst))⟩, hB⟩

/-! ### The rules of all ages -/

/-- A rule of one step for every age from t₀ on, made total by a constant below it. -/
structure Rules (α : unitInterval) (c C t₀ : ℝ) (B : ℝ → ℝ)
    (F : ℝ → Bool → Catalogue × ℝ → ℤ × ℤ) : Prop where
  meas : ∀ s τ, Measurable (F s τ)
  cut : ∀ s τ x x' θ, atCut (s / (α:ℝ)).toNNReal x = atCut (s / (α:ℝ)).toNNReal x' →
    F s τ (x, θ) = F s τ (x', θ)
  step : ∀ s, t₀ ≤ s → StepRule.{v} α c C s (B s) (F s)

lemma rules_exist (h : UniformDirections.{v}) :
    ∃ c C s₀ : ℝ, 0 < c ∧ 1 ≤ C ∧ 1 ≤ s₀ ∧ ∀ (α : unitInterval) (t₀ : ℝ) (B : ℝ → ℝ),
      0 < (α:ℝ) → s₀ ≤ t₀ → ∃ F, Rules.{v} α c C t₀ B F := by
  classical
  obtain ⟨c, C, s₀, hc, hC, hs₀, h⟩ := step_rule h
  refine ⟨c, C, s₀, hc, hC, hs₀, fun α t₀ B hα ht => ?_⟩
  choose! F hF using fun s (hs : s₀ ≤ s) => h α hα s (B s) hs
  refine ⟨fun s => if t₀ ≤ s then F s else fun _ _ => (0, 0), fun s τ => ?_,
    fun s τ x x' θ e => ?_, fun s hs => ?_⟩
  · by_cases k : t₀ ≤ s
    · simpa only [k, ite_true] using (hF s (ht.trans k)).meas τ
    · simpa only [k, ite_false] using measurable_const
  · by_cases k : t₀ ≤ s
    · simpa only [k, ite_true] using (hF s (ht.trans k)).cut τ x x' θ e
    · simp only [k, ite_false]
  · simpa only [hs, ite_true] using hF s (ht.trans hs)

/-! ### The stages -/

/-- The costs of the stages add up to at most K₂ B(t) u^k₁, as in `Ring.Join.stages_cost`, with K₂
chosen before the scale B. -/
lemma stage_costs {a R c C C₁ k₁ : ℝ} (ha : 0 < a) (hR1 : 1 ≤ R)
    (hc : 0 < c) (hC₁ : 1 ≤ C₁) (hk₁ : 1 ≤ k₁) :
    ∃ K₂ : ℝ, 0 ≤ K₂ ∧ ∀ (B : ℝ → ℝ) (t₀ b : ℝ), Ratios B t₀ a b R →
      ∀ (u t : ℝ) (J : ℕ), 1 ≤ u → t₀ ≤ t → (∀ j < J, t₀ ≤ stepLen t C₁ k₁ u j) →
      ∑ j ∈ Finset.range J, B (stepLen t C₁ k₁ u j) / c *
          (stageCount C₁ k₁ u j * Real.log (max C 1) + 2 * (u + j)) ≤ K₂ * B t * u ^ k₁ := by
  set q : ℝ := (1 / 2) ^ a
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) ha
  obtain ⟨S, hS0, hS⟩ := poly_geom_sum hq0 hq1 (by linarith : 0 ≤ k₁)
  set L := Real.log (max C 1)
  have hL : 0 ≤ L := Real.log_nonneg (le_max_right _ _)
  set K' := 2 * R * C₁ * (L + 2) / c
  have hK' : 0 ≤ K' := by positivity
  refine ⟨K' * S, mul_nonneg hK' hS0, fun B t₀ b hR u t J hu htt hJ => ?_⟩
  have ht : 0 ≤ t := by linarith [hR.1]
  have hBt : 0 < B t := hR.2.2.2.2.2.1 t htt
  have term : ∀ j < J, B (stepLen t C₁ k₁ u j) / c *
      (stageCount C₁ k₁ u j * L + 2 * (u + j)) ≤ K' * B t * ((u + j) ^ k₁ * q ^ j) := by
    intro j hj
    set l := stepLen t C₁ k₁ u j
    set mj : ℝ := ((stageCount C₁ k₁ u j : ℕ) : ℝ)
    set x : ℝ := u + j
    have hx : 1 ≤ x := by simp only [x]; linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
    have hmj1 : 1 ≤ mj := by
      simp only [mj]; exact_mod_cast stageCount_pos (k₁ := k₁) hC₁ (by linarith) hu j
    have hl : t₀ ≤ l := hJ j hj
    have h2j : (0 : ℝ) < 2 ^ j := by positivity
    have hlt : l ≤ t := by
      simp only [l, stepLen, stageLen]
      calc t / 2 ^ j / (2 * mj) ≤ t / 2 ^ j := div_le_self (by positivity) (by linarith)
        _ ≤ t := div_le_self ht (one_le_pow₀ (by norm_num))
    have hBl0 : 0 < B l := hR.2.2.2.2.2.1 l hl
    have ht0 : 0 < t := by linarith [hR.1]
    have hratio : l / t ≤ (1 / 2) ^ j := by
      simp only [l, stepLen, stageLen]
      rw [div_le_iff₀ ht0]
      calc t / 2 ^ j / (2 * mj) ≤ t / 2 ^ j := div_le_self (by positivity) (by linarith)
        _ = (1 / 2) ^ j * t := by rw [one_div_pow]; ring
    have hBl : B l ≤ R * B t * q ^ j := by
      calc B l ≤ R * B t * (l / t) ^ a := scale_down hR hl hlt
        _ ≤ R * B t * ((1 / 2) ^ j) ^ a := by
            gcongr
            exact div_nonneg (by linarith [hR.1]) ht0.le
        _ = R * B t * q ^ j := by
            congr 1
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
              Real.rpow_mul (by norm_num), Real.rpow_natCast]
    have hxk : x ≤ x ^ k₁ := by
      calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
        _ ≤ x ^ k₁ := Real.rpow_le_rpow_of_exponent_le hx hk₁
    have hxk1 : 1 ≤ x ^ k₁ := Real.one_le_rpow hx (by linarith)
    have hceil : C₁ * x ^ k₁ ≤ mj := Nat.le_ceil _
    have hmj : mj ≤ 2 * C₁ * x ^ k₁ := by
      have := Nat.ceil_lt_add_one (show 0 ≤ C₁ * x ^ k₁ by positivity)
      have h1 : 1 ≤ C₁ * x ^ k₁ := by nlinarith
      simp only [mj, stageCount]
      linarith
    have hxm : x ≤ mj := by nlinarith
    calc B l / c * (mj * L + 2 * x) ≤ B l / c * (mj * (L + 2)) := by
          gcongr; nlinarith
      _ ≤ (R * B t * q ^ j) / c * ((2 * C₁ * x ^ k₁) * (L + 2)) := by
          gcongr
      _ = K' * B t * (x ^ k₁ * q ^ j) := by simp only [K']; ring
  calc ∑ j ∈ Finset.range J, B (stepLen t C₁ k₁ u j) / c *
        (stageCount C₁ k₁ u j * L + 2 * (u + j))
      ≤ ∑ j ∈ Finset.range J, K' * B t * ((u + j) ^ k₁ * q ^ j) :=
        Finset.sum_le_sum fun j hj => term j (Finset.mem_range.mp hj)
    _ = K' * B t * ∑ j ∈ Finset.range J, (u + j) ^ k₁ * q ^ j := (Finset.mul_sum _ _ _).symm
    _ ≤ K' * B t * (S * u ^ k₁) := by gcongr; exact hS u hu J
    _ = K' * S * B t * u ^ k₁ := by ring

/-- The best possible reward of a straight path over the sticky age s, in physical units. -/
def level {S : Type v} [MeasurableSpace S] (X : Diagram S) (s : ℝ) : ℝ :=
  (s * X.speed 0 + X.drift * s) / X.d

/-- The physical length of an interval of sticky length s. -/
def len {S : Type v} [MeasurableSpace S] (X : Diagram S) (s : ℝ) : Time := (s / (X.α:ℝ)).toNNReal

/-- The walk of the stages: the stage j has steps of sticky length `stepLen t C₁ k₁ u j`, read down
from the physical time top, towards y. -/
def staged {S : Type v} [MeasurableSpace S] (X : Diagram S)
    (F : ℝ → Bool → Catalogue × ℝ → ℤ × ℤ) {C₁ k₁ u : ℝ} (hm : ∀ j, 1 ≤ stageCount C₁ k₁ u j)
    (t : ℝ) (top : Time) (y : ℝ) (x : ℤ) : ℕ → Catalogue × (ℕ → ℝ) → ℤ × ℝ :=
  walkG (fun k => F (stepLen t C₁ k₁ u (stageOf hm k))) (fun _ => y) x
    (fun k => level X (stepLen t C₁ k₁ u (stageOf hm k)))
    (cut top fun k => len X (stepLen t C₁ k₁ u (stageOf hm k)))

/-- L:mix-a35, one pair, before the last stage. After J stages the walk is within D B(h)² of y,
where h is the age that is left, and it has cost at most K₂ B(t) u^k₁ in the unit 1 / d, except
with probability Cst exp(-u). The constants come before the fraction. -/
theorem stages_near {a b R c C D : ℝ} (ha : 0 < a) (hab : a < b) (hb2 : b < 1/2) (hR1 : 1 ≤ R)
    (hc : 0 < c) (hC : 1 ≤ C) (hD : 1 ≤ D) :
    ∃ C₁ K₂ Cst : ℝ, 1 ≤ C₁ ∧ 0 ≤ K₂ ∧ 0 ≤ Cst ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (t₀ : ℝ) (B : ℝ → ℝ)
        (F : ℝ → Bool → Catalogue × ℝ → ℤ × ℤ) (U : ℕ → S → ℝ),
        Ratios B t₀ a b R → (∀ s, t₀ ≤ s → IsScale X s (B s)) → Rules.{v} X.α c C t₀ B F →
        (∀ j, Measurable (U j)) → (∀ j, HasLaw (U j) unif X.law) → iIndepFun U X.law →
        IndepFun (fun ω => (X.N ω, X.B ω)) (fun ω j => U j ω) X.law →
        ∀ (u t : ℝ) (top : Time) (J : ℕ) (x y : ℤ) (hm : ∀ j, 1 ≤ stageCount C₁ (2 * a)⁻¹ u j),
          1 ≤ u → t₀ ≤ t → t / X.α ≤ (top : ℝ) →
          (∀ j < J, t₀ ≤ stepLen t C₁ (2 * a)⁻¹ u j) → |(y : ℝ) - x| ≤ D * B t ^ 2 →
          X.law {ω | ¬ (|(y : ℝ) - (staged X F hm t top y x (cumul (stageCount C₁ (2 * a)⁻¹ u) J)
                (record X.N X.B ω, fun i => U i ω)).1| ≤ D * B (stageLen t J) ^ 2 ∧
              (staged X F hm t top y x (cumul (stageCount C₁ (2 * a)⁻¹ u) J)
                (record X.N X.B ω, fun i => U i ω)).2 ≤
                  K₂ * B t * u ^ (2 * a)⁻¹ / X.d)} ≤ ENNReal.ofReal (Cst * exp (-u)) := by
  set k₁ : ℝ := (2 * a)⁻¹ with hk₁_def
  have hk₁ : 1 ≤ k₁ := (one_le_inv₀ (by linarith)).mpr (by linarith)
  have hC0 : 0 < C := by linarith
  set lam : ℝ := min (c / 2) (c * c ^ 2 / (64 * (exp (c ^ 2 / 2) * C)))
  have hl : 0 < lam := lt_min (by linarith) (by positivity)
  have hlk : lam ≤ c / 2 := min_le_left _ _
  have hlc : lam ≤ c * c ^ 2 / (64 * (exp (c ^ 2 / 2) * C)) := min_le_right _ _
  set ρ : ℝ≥0∞ := ENNReal.ofReal (1 - c * lam / 4)
  have hρ : ρ < 1 := by
    simp only [ρ]
    rw [ENNReal.ofReal_lt_one]
    nlinarith
  set K' : ℝ≥0∞ := ENNReal.ofReal (exp (c ^ 2 / 2) * C) * (1 - ρ)⁻¹
  have hK'fin : K' ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hρ).ne')
  obtain ⟨m₀, hm₀1, hm₀⟩ := stage_rate (A := D * R ^ 2) (by positivity) hc hb2
  obtain ⟨C₁', hC₁'1, hC₁'⟩ := stage_count (κ := lam * D / R ^ 2) ha (by positivity)
  set C₁ := max C₁' m₀
  have hC₁ : 1 ≤ C₁ := hC₁'1.trans (le_max_left _ _)
  obtain ⟨K₂, hK₂0, hK₂⟩ := stage_costs (C := C) ha hR1 hc hC₁ hk₁
  refine ⟨C₁, K₂, (2 + K'.toReal) * 2, hC₁, hK₂0, by positivity, ?_⟩
  intro S _ X t₀ B F U hR hA hF hUm hUl hUi hXU u t top J x y hm hu ht htop hJ hxy
  have ht0 : 1 ≤ t₀ := hR.1
  have hd := X.d_pos
  have hα : (0:ℝ) < X.α := X.pos
  set m := stageCount C₁ k₁ u with hm_def
  set l : ℕ → ℝ := fun j => stepLen t C₁ k₁ u j with hl_def
  have hlt₀ : ∀ j < J, t₀ ≤ l j := hJ
  have hl0 : ∀ j < J, 0 < l j := fun j hj => by linarith [hlt₀ j hj]
  have hBl : ∀ j < J, 0 < B (l j) := fun j hj => hR.2.2.2.2.2.1 _ (hlt₀ j hj)
  have hlen : ∀ j < J, ((len X (l j) : Time) : ℝ) = l j / X.α := fun j hj =>
    Real.coe_toNNReal _ (div_nonneg (hl0 j hj).le hα.le)
  have hk0 : (0 : ℝ) ≤ k₁ := by linarith
  have hmR : ∀ j, (1 : ℝ) ≤ m j := fun j => by exact_mod_cast stageCount_pos hC₁ hk0 hu j
  have hmC : ∀ j, C₁ * (u + j) ^ k₁ ≤ m j := fun j => Nat.le_ceil _
  have hx1 : ∀ j : ℕ, (1 : ℝ) ≤ (u + j) ^ k₁ := fun j =>
    Real.one_le_rpow (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]) hk0
  have hfill : ∀ j < J, 2 * (m j : ℝ) * l j = stageLen t j := fun j _ => by
    linarith [stage_fill hC₁ hk0 hu t j]
  have hnext : ∀ j < J, (m j : ℝ) * l j = stageLen t (j + 1) := fun j _ => by
    rw [stage_fill hC₁ hk0 hu t j]; simp only [stageLen, pow_succ]; ring
  have mom := fun j (hj : j < J) k τ =>
    step_moments (hF.step _ (hlt₀ j hj)) hc rfl (hA _ (hlt₀ j hj)) (hUm k) (hUl k)
      (hXU.comp measurable_id (measurable_pi_apply k)) τ
  have hfit : ∑ i ∈ Finset.range (cumul m J), len X (l (stageOf hm i)) ≤ top := by
    rw [← NNReal.coe_le_coe, NNReal.coe_sum,
      sum_stages hm (fun j => ((len X (l j) : Time) : ℝ)) J]
    have e : ∑ j ∈ Finset.range J, (m j : ℝ) * ((len X (l j) : Time) : ℝ) =
        (∑ j ∈ Finset.range J, stageLen t j / 2) / X.α := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hlen j (Finset.mem_range.mp hj), ← mul_div_assoc]
      congr 1
      linarith [hfill j (Finset.mem_range.mp hj)]
    rw [e, stages_used]
    have : 0 ≤ stageLen t J := div_nonneg (by linarith) (by positivity)
    exact (div_le_div_of_nonneg_right (by linarith) hα.le).trans htop
  have hRm : ∀ j < J, D * B (stageLen t j) ^ 2 / B (l j) ^ 2 ≤ c * m j / 4 := fun j hj => by
    have sc := (stage_scales hR (hlt₀ j hj) (hmR j) (by linarith : (0:ℝ) ≤ D)).1
    rw [hfill j hj] at sc
    refine sc.trans (hm₀ _ ?_)
    calc m₀ ≤ C₁ := le_max_right _ _
      _ ≤ C₁ * (u + j) ^ k₁ := le_mul_of_one_le_right (by linarith) (hx1 j)
      _ ≤ m j := hmC j
  have hfail : ∀ j < J, 2 * (u + j) ≤ lam * (D * B (stageLen t (j + 1)) ^ 2 / B (l j) ^ 2) :=
    fun j hj => by
    have sc := (stage_scales hR (hlt₀ j hj) (hmR j) (by linarith : (0:ℝ) ≤ D)).2
    rw [hnext j hj] at sc
    have hcount := hC₁' (u + j) (m j) (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)])
      (le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]) _)) (hmC j))
    calc 2 * (u + j) ≤ lam * D / R ^ 2 * (m j : ℝ) ^ (2 * a) := hcount
      _ = lam * (D * (m j : ℝ) ^ (2 * a) / R ^ 2) := by ring
      _ ≤ lam * (D * B (stageLen t (j + 1)) ^ 2 / B (l j) ^ 2) := by gcongr
  have SW := stages_walk X.clocks hm J (fun j => F (l j)) (fun j => hF.meas (l j))
    (fun j => len X (l j)) (fun j => hF.cut (l j)) (fun j => level X (l j)) top y x hfit
    hUm hUi hXU hc hl hlk hlc (fun j => B (l j) ^ 2) (fun j hj => pow_pos (hBl j hj) 2)
    (fun j hj k τ => (mom j hj k τ).1)
    (fun j => D * B (stageLen t j) ^ 2) hRm (fun j => c / (B (l j) / X.d))
    (fun j => B (l j) / X.d / c * (m j * Real.log (max C 1) + 2 * (u + j)))
    (fun j hj => div_pos hc (div_pos (hBl j hj) hd)) C
    (fun j hj k τ => (mom j hj k τ).2)
  have sumT : ∑ j ∈ Finset.range J, B (l j) / X.d / c * (m j * Real.log (max C 1) + 2 * (u + j)) ≤
      K₂ * B t * u ^ k₁ / X.d := by
    refine le_trans (le_of_eq ?_)
      (div_le_div_of_nonneg_right (hK₂ B t₀ b hR u t J hu ht hJ) hd.le)
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hcum0 : cumul m 0 = 0 := by simp [cumul]
  refine le_trans (measure_mono ?_) (SW.trans ?_)
  · intro q hq
    simp only [Set.mem_ofPred_eq] at hq ⊢
    refine ⟨?_, fun hgood => hq ⟨hgood.1, ?_⟩⟩
    · rw [hcum0]
      simpa [walkG, stageLen] using hxy
    · have h2 := hgood.2
      rw [hcum0] at h2
      simp only [walkG, sub_zero] at h2
      exact h2.trans sumT
  · set e : ℕ → ℝ≥0∞ := fun j => ENNReal.ofReal (exp (-(2 * (u + j))))
    have term : ∀ j ∈ Finset.range J,
        (1 + K') * ENNReal.ofReal (exp (-(lam * (D * B (stageLen t (j + 1)) ^ 2 / B (l j) ^ 2)))) +
          ENNReal.ofReal C ^ m j * ENNReal.ofReal (exp (-(c / (B (l j) / X.d) *
            (B (l j) / X.d / c * (m j * Real.log (max C 1) + 2 * (u + j)))))) ≤ (2 + K') * e j := by
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have a1 : ENNReal.ofReal (exp (-(lam * (D * B (stageLen t (j + 1)) ^ 2 / B (l j) ^ 2)))) ≤
          e j := ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith [hfail j hj']))
      have a2 := cost_tail (s := 2 * (u + j)) (div_pos (hBl j hj') hd) hc (C := C) (m j)
      calc _ ≤ (1 + K') * e j + e j := add_le_add (by gcongr) a2
        _ = (2 + K') * e j := by ring
    have hsum : ∑ j ∈ Finset.range J, e j ≤ ENNReal.ofReal (2 * exp (-u)) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => (exp_pos _).le)]
      exact ENNReal.ofReal_le_ofReal (geom_tail (by linarith) J)
    calc _ ≤ ∑ j ∈ Finset.range J, (2 + K') * e j := Finset.sum_le_sum term
      _ = (2 + K') * ∑ j ∈ Finset.range J, e j := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 + K') * ENNReal.ofReal (2 * exp (-u)) := by gcongr
      _ = ENNReal.ofReal ((2 + K'.toReal) * 2 * exp (-u)) := by
          rw [mul_assoc, ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 2 + K'.toReal),
            ENNReal.ofReal_add (by norm_num) ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hK'fin,
            ENNReal.ofReal_ofNat]

end TetrominoDeposition.Mix.Joins
