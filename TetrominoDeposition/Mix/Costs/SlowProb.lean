/-
Le Chen. Proof of L:mix-cost: the probability of the bounds of one window
for the paths below the cutoff speed. All divisions of H into 2^j parts are used at once.
Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Costs.Slow
import TetrominoDeposition.Mix.PathCost.Lower
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.Costs

open Ages (Diagram)
open Bins (growth)

/-- The failures of the bands of many parts have a sum of the order exp (-w). -/
lemma bands_tail {F c ν M₀ : ℝ} (hF : 0 < F) (hc : 0 < c) (hν : 0 < ν) :
    ∃ (B₁ K : ℝ) (k₁ : ℕ), 1 < B₁ ∧ M₀ ≤ B₁ ∧ 0 < K ∧ 1 ≤ k₁ ∧ ∀ (w : ℝ) (j : ℕ), 1 ≤ w →
      B₁ * w ^ k₁ ≤ 2 ^ j →
        F * Real.exp (-(c * (2 ^ j : ℝ) ^ ν)) ≤ K * Real.exp (-w) / 2 / 2 ^ j := by
  obtain ⟨K₀, hK₀, hK⟩ := power_absorb 1 (half_pos hc) hν
  let k₁ := ⌈1 / ν⌉₊
  have hk : 1 / ν ≤ k₁ := Nat.le_ceil _
  have hk1 : 1 ≤ k₁ := Nat.ceil_pos.2 (by positivity)
  let b := (2 / c) ^ (1 / ν)
  have hb : 0 < b := by positivity
  let B₁ := max (max 2 M₀) b
  have B2 : 2 ≤ B₁ := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨B₁, 2 * F * K₀, k₁, by linarith, (le_max_right _ _).trans (le_max_left _ _),
    by positivity, hk1, fun w j hw hj => ?_⟩
  have hw0 : 0 < w := by linarith
  set M : ℝ := 2 ^ j with hM
  have hM1 : 1 ≤ M := one_le_pow₀ one_le_two
  have hM0 : 0 < M := by linarith
  have h1 : w ≤ c / 2 * M ^ ν := by
    have h2 : 2 / c * w ≤ M ^ ν := by
      calc 2 / c * w = (b * w ^ (1 / ν)) ^ ν := by
            rw [Real.mul_rpow hb.le (by positivity)]
            simp only [b]
            rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul hw0.le, one_div_mul_cancel hν.ne',
              Real.rpow_one, Real.rpow_one]
        _ ≤ (B₁ * w ^ k₁) ^ ν := by
            refine Real.rpow_le_rpow (by positivity) ?_ hν.le
            refine mul_le_mul (le_max_right _ _) ?_ (by positivity) (by positivity)
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le hw hk
        _ ≤ M ^ ν := Real.rpow_le_rpow (by positivity) hj hν.le
    have h3 := mul_le_mul_of_nonneg_left h2 (half_pos hc).le
    calc w = c / 2 * (2 / c * w) := by field_simp
      _ ≤ _ := h3
  have h4 : Real.exp (-(c / 2 * M ^ ν)) ≤ K₀ / M := by
    rw [le_div_iff₀ hM0, mul_comm]
    have := hK M hM1
    rw [pow_one] at this
    refine this.trans (mul_le_of_le_one_right hK₀.le ?_)
    rw [Real.exp_le_one_iff]
    exact neg_nonpos.2 (by positivity)
  have h5 : Real.exp (-(c * M ^ ν)) ≤ Real.exp (-w) * (K₀ / M) := by
    have e : -(c * M ^ ν) = -(c / 2 * M ^ ν) + -(c / 2 * M ^ ν) := by ring
    rw [e, Real.exp_add]
    exact mul_le_mul (Real.exp_le_exp.2 (by linarith)) h4 (Real.exp_pos _).le (Real.exp_pos _).le
  calc F * Real.exp (-(c * M ^ ν)) ≤ F * (Real.exp (-w) * (K₀ / M)) := by gcongr
    _ = _ := by ring

theorem slow_prob (HS : UniformScale.{v}) (HP : UniformPowerRatio.{v}) (HJ : UniformJoins.{v})
    (HB : UniformBins.{v}) (HU : FewUpper.{v}) (HL : FewLower.{v}) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε < 1) :
    ∃ (p : ℕ) (r₀ C : ℝ), 1 ≤ p ∧ 1 ≤ r₀ ∧ 1 ≤ C ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (W : ℝ → ℝ) (rs s H z w : ℝ), r₀ ≤ rs →
        ScaleFrom X rs W → 1 ≤ w → rs ≤ H → C * w ^ p ≤ H → H ≤ s →
          X.law.real {ω | ¬ Slow X s H (W H ^ 2) z (W rs ^ 2 / rs) ε (C * w ^ p * W H) ω} ≤
            C * Real.exp (-w) := by
  obtain ⟨F, c, ν, M₀, r₁, hF, hc, hν, hM₀, hr₁, hband⟩ :=
    band_prob HS HP HJ HB (D := 8) (by norm_num) hε
  obtain ⟨B₁, K, k₁, hB₁, hMB, hK, hk₁, htail⟩ := bands_tail (M₀ := M₀) hF hc hν
  obtain ⟨P₀, r₂, hP₀, hr₂, hG⟩ := growth HS HP (Q := 8) (by norm_num)
  obtain ⟨_, _, _, t₀, -, -, -, -, ht₀, hR⟩ := HP
  obtain ⟨p₁, C₁, hC₁, hL⟩ := HL
  obtain ⟨p₂, C₂, hC₂, hU⟩ := HU k₁
  let b := 8 * B₁
  have hb : 1 ≤ b := by simp only [b]; linarith
  let p := p₁ + p₂ + k₁
  let C := C₁ + 8 * P₀ * B₁ + C₂ * b ^ p₂ + (K + C₁ + C₂)
  have c₀ : 0 ≤ 8 * P₀ * B₁ := by positivity
  have c₁ : C₂ ≤ C₂ * b ^ p₂ := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hb)
  have hC : 1 ≤ C := by simp only [C]; linarith
  refine ⟨p, max (max r₁ r₂) t₀, C, by omega, hr₁.trans ((le_max_left _ _).trans (le_max_left _ _)),
    hC, fun S _ X W rs s H z w hrs hW hw hrH hH hs => ?_⟩
  have := X.prob
  have a₁ : r₁ ≤ rs := (le_max_left _ _).trans ((le_max_left _ _).trans hrs)
  have a₂ : r₂ ≤ rs := (le_max_right _ _).trans ((le_max_left _ _).trans hrs)
  have a₃ : t₀ ≤ rs := (le_max_right _ _).trans hrs
  have rs0 : 0 < rs := by linarith
  have hH0 : 0 < H := by linarith
  have hw0 : 0 < w := by linarith
  have q₁ : w ^ p₁ ≤ w ^ p := pow_le_pow_right₀ hw (by omega)
  have q₂ : w ^ p₂ ≤ w ^ p := pow_le_pow_right₀ hw (by omega)
  have q₃ : w ^ k₁ ≤ w ^ p := pow_le_pow_right₀ hw (by omega)
  have q0 : 0 < w ^ p := by positivity
  have hbw : 1 ≤ b * w := one_le_mul_of_one_le_of_one_le hb hw
  have hWH := hW H hrH
  have hW1 : 1 ≤ W H := hWH.1
  have t₁ : C₁ * w ^ p₁ ≤ C₁ * w ^ p := by gcongr
  have t₂ : C₂ * (b * w) ^ p₂ ≤ C₂ * b ^ p₂ * w ^ p := by
    rw [mul_pow, ← mul_assoc]; gcongr
  have t₃ : 8 * P₀ * (B₁ * w ^ k₁) ≤ 8 * P₀ * B₁ * w ^ p := by
    rw [← mul_assoc]; gcongr
  have t₄ : 0 ≤ (K + C₁ + C₂) * w ^ p := by positivity
  have eC : C * w ^ p = C₁ * w ^ p + 8 * P₀ * B₁ * w ^ p + C₂ * b ^ p₂ * w ^ p +
      (K + C₁ + C₂) * w ^ p := by simp only [C]; ring
  have t₅ : 0 ≤ C₁ * w ^ p := by positivity
  have t₆ : 0 ≤ 8 * P₀ * B₁ * w ^ p := by positivity
  have t₇ : 0 ≤ C₂ * b ^ p₂ * w ^ p := by positivity
  let N₁ : Set S := {ω | ¬ ∀ (r f : ℝ) (x y : ℤ), InWindow s H (W H ^ 2) z r f x y →
    CostsAtLeast X r f x y (-(C₁ * w ^ p₁ * W H)) ω}
  let N₂ : Set S := {ω | ¬ ∀ (r f : ℝ) (x y : ℤ), InWindow s H ((b * w) ^ k₁ * W H ^ 2) z r f x y →
    |(x:ℝ) - y| ≤ (b * w) ^ k₁ * W H ^ 2 → Connects X r f x y (C₂ * (b * w) ^ p₂ * W H) ω}
  let E : ℕ → Set S := fun j => {ω | (rs ≤ H / 2 ^ j ∧ B₁ * w ^ k₁ ≤ 2 ^ j) ∧
    ¬ Band X s (H / 2 ^ j) (2 ^ j) (W (H / 2 ^ j)) 8 ε z ω}
  have e₁ : X.law.real N₁ ≤ C₁ * Real.exp (-w) := hL S X s H (W H) z w hw (by linarith) hWH hs
  have e₂ : X.law.real N₂ ≤ C₂ * Real.exp (-w) := by
    refine (hU S X s H (W H) z (b * w) hbw (by linarith) hWH hs).trans ?_
    have : w ≤ b * w := le_mul_of_one_le_left hw0.le hb
    gcongr
  have e₃ : ∀ j, X.law.real (E j) ≤ K * Real.exp (-w) / 2 / 2 ^ j := by
    intro j
    by_cases h : rs ≤ H / 2 ^ j ∧ B₁ * w ^ k₁ ≤ 2 ^ j
    · have hM : M₀ ≤ 2 ^ j :=
        (hMB.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hw))).trans h.2
      refine (measureReal_mono ?_).trans ((hband S X (H / 2 ^ j) (W (H / 2 ^ j)) (2 ^ j) s z
        (a₁.trans h.1) hM (hW _ h.1) (by rw [mul_div_cancel₀ _ (by positivity)]; exact hs)).trans
          (htail w j hw h.2))
      rintro ω ⟨-, hω⟩
      exact hω
    · have e : E j = ∅ := eq_empty_of_forall_notMem fun ω hω => h hω.1
      rw [e, measureReal_empty]
      positivity
  have e₄ := PathCost.union_tail (P := X.law) (E := E) (by positivity) e₃
  have incl : {ω | ¬ Slow X s H (W H ^ 2) z (W rs ^ 2 / rs) ε (C * w ^ p * W H) ω} ⊆
      N₁ ∪ (N₂ ∪ ⋃ j, E j) := by
    intro ω hω
    by_contra hno
    simp only [mem_union, not_or] at hno
    obtain ⟨n₁, n₂, n₃⟩ := hno
    have g₁ := not_not.1 n₁
    have g₂ := not_not.1 n₂
    have big : 1 ≤ (b * w) ^ k₁ := one_le_pow₀ hbw
    have big2 : 8 * (B₁ * w ^ k₁) ≤ (b * w) ^ k₁ := by
      rw [mul_pow, ← mul_assoc]
      have : b ≤ b ^ k₁ := le_self_pow₀ hb (by omega)
      gcongr
    have big3 : W H ^ 2 ≤ (b * w) ^ k₁ * W H ^ 2 := le_mul_of_one_le_left (by positivity) big
    refine hω (slow_of (C₁ := C₁ * w ^ p₁) (C₂ := C₂ * (b * w) ^ p₂) (B₁ := B₁) (k₁ := k₁)
      (w := w) hε hε1 rs0 hrH hw hB₁ (by linarith) hW
      (fun a ha => hG S X a (W a) (a₂.trans ha) (hW a ha)) (fun a ha haH => ?_) g₁
      (fun r f x y hin hd => g₂ r f x y ?_ (hd.trans (by gcongr))) (fun j h1 h2 => ?_)
      (by positivity) (by positivity) (by linarith))
    · have h1 := (hR S X a H (W a) (W H) (a₃.trans ha) haH (hW a ha) hWH).2.2
      have ha0 : 0 < a := by linarith
      have hWa : 0 < W a := one_pos.trans_le (hW a ha).1
      rw [div_le_iff₀ hWa] at h1
      calc W H ^ 2 ≤ (Real.sqrt (H / a) * W a) ^ 2 := by gcongr
        _ = _ := by rw [mul_pow, Real.sq_sqrt (by positivity)]
    · obtain ⟨i₁, i₂, i₃, i₄, i₅⟩ := hin
      exact ⟨i₁, i₂, i₃, i₄, i₅.imp (fun k => k.trans big3) fun k => k.trans big3⟩
    · by_contra h
      exact n₃ (mem_iUnion.2 ⟨j, ⟨h1, h2⟩, h⟩)
  have e0 : 0 < Real.exp (-w) := Real.exp_pos _
  calc _ ≤ X.law.real (N₁ ∪ (N₂ ∪ ⋃ j, E j)) := measureReal_mono incl
    _ ≤ X.law.real N₁ + (X.law.real N₂ + X.law.real (⋃ j, E j)) :=
        (measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _))
    _ ≤ (K + C₁ + C₂) * Real.exp (-w) := by linarith
    _ ≤ C * Real.exp (-w) := by
        refine mul_le_mul_of_nonneg_right ?_ e0.le
        have : 0 ≤ C₂ * b ^ p₂ := by positivity
        simp only [C]; linarith

end TetrominoDeposition.Mix.Costs
