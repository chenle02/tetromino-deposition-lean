/-
Le Chen. L:mix-repeat, the first age. All conditions on the age s hold from an age on that
depends on the lower bound c s^q ≤ A only and not on the scale function itself. So it is
common to all fractions. Also the count of sites near a point, and the scale grows with the
age. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.CutDual
public import TetrominoDeposition.Mix.RepeatTarget
import TetrominoDeposition.Mix.ScoreSticky
import TetrominoDeposition.Shells.Repeat.Small
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Set Filter Topology

namespace TetrominoDeposition.Mix.Repeated

open Ages (Diagram)
open Shells.Variables (kappa)

/-- The logarithmic size of a window of the radius M s. -/
def logSize (u M s : ℝ) : ℝ := u + 2 * Real.log (2 + M * s)

lemma logSize_power {u M r : ℝ} (hu : 1 ≤ u) (hM : 0 ≤ M) (hr : 0 < r) (p : ℕ) :
    ∃ E : ℝ, 0 < E ∧ ∀ s, 1 ≤ s → 0 ≤ logSize u M s ∧ logSize u M s ^ p ≤ E * s ^ r := by
  obtain ⟨E, hE, h⟩ := Shells.Intervals.log_power hr hM p
  refine ⟨(u + 2) ^ p * E, by positivity, fun s hs => ?_⟩
  have h0 : 0 ≤ M * s := mul_nonneg hM (by linarith)
  have h1 : 0 ≤ Real.log (2 + M * s) := Real.log_nonneg (by linarith)
  have h2 : 0 ≤ logSize u M s := by unfold logSize; linarith
  refine ⟨h2, ?_⟩
  have h3 : logSize u M s ≤ (u + 2) * (1 + Real.log (2 + M * s)) := by
    unfold logSize; nlinarith
  calc _ ≤ ((u + 2) * (1 + Real.log (2 + M * s))) ^ p := pow_le_pow_left₀ h2 h3 p
    _ = (u + 2) ^ p * (1 + Real.log (2 + M * s)) ^ p := mul_pow _ _ _
    _ ≤ (u + 2) ^ p * (E * s ^ r) := mul_le_mul_of_nonneg_left (h s hs) (by positivity)
    _ = _ := by ring

/-- A power beats a constant times a smaller power. -/
lemma power_wins {a b G ρ : ℝ} (hab : a < b) (hρ : 0 < ρ) :
    ∀ᶠ s : ℝ in atTop, G * s ^ a ≤ ρ * s ^ b := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.2 hab)).eventually_ge_atTop (G / ρ),
    eventually_gt_atTop (0:ℝ)] with s h h0
  have h1 : G ≤ ρ * s ^ (b - a) := by rwa [div_le_iff₀' hρ] at h
  have h2 : s ^ b = s ^ (b - a) * s ^ a := by rw [← Real.rpow_add h0]; ring_nf
  rw [h2, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg h0.le _)

/-- **The first age.** The numbers a₁ A, d₁ A and h₁ A are the long length, the short length and the
size of the error. -/
theorem first_age {c q C u M a₁ d₁ h₁ ξ : ℝ} (hc : 0 < c) (hq : 0 < q) (hC : 0 ≤ C) (hu : 1 ≤ u)
    (hM : 0 ≤ M) (ha : 0 < a₁) (hd : 0 < d₁) (hh : 0 < h₁) (hξ : 0 < ξ) (G T : ℝ) (p : ℕ) :
    ∃ s₁ : ℝ, 1 ≤ s₁ ∧ ∀ s A : ℝ, s₁ ≤ s → c * s ^ q ≤ A → A ≤ Real.sqrt s →
      T ≤ s ∧ G ≤ A ∧ a₁ * A ≤ s ∧ C * logSize u M s ^ p ≤ d₁ * A ∧
      C * Real.sqrt (a₁ * A) * logSize u M s ^ p ≤ h₁ * A ∧
      M * s * Real.exp (-3 * (d₁ * A)) ≤ ξ := by
  obtain ⟨E, hE, hlog⟩ := logSize_power hu hM (show 0 < q / 4 by positivity) p
  have hexp : Tendsto (fun s : ℝ => M * ((s ^ q) ^ (1 / q) * Real.exp (-(3 * d₁ * c) * s ^ q)))
      atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / q) (3 * d₁ * c)
      (by positivity)).comp (tendsto_rpow_atTop hq)).const_mul M
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 ((eventually_ge_atTop (max 1 T)).and
    (((tendsto_rpow_atTop hq).eventually_ge_atTop (G / c)).and
    ((eventually_ge_atTop (a₁ ^ 2)).and
    ((power_wins (a := q / 4) (b := q) (G := C * E) (ρ := d₁ * c) (by linarith)
      (by positivity)).and
    ((power_wins (a := q / 4) (b := q / 2) (G := C * Real.sqrt a₁ * E) (ρ := h₁ * Real.sqrt c)
      (by linarith) (by positivity)).and
    (hexp.eventually (gt_mem_nhds hξ)))))))
  refine ⟨max 1 s₁, le_max_left _ _, fun s A hs low up => ?_⟩
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hs₁ s ((le_max_right _ _).trans hs)
  have s1 : 1 ≤ s := (le_max_left _ _).trans hs
  have s0 : 0 < s := by linarith
  have hA : 0 < A := (mul_pos hc (Real.rpow_pos_of_pos s0 q)).trans_le low
  obtain ⟨l0, l1⟩ := hlog s s1
  have lp := pow_nonneg l0 p
  refine ⟨(le_max_right _ _).trans m1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀' hc] at m2; exact m2.trans low
  · have h1 : a₁ ≤ Real.sqrt s := Real.le_sqrt_of_sq_le m3
    calc a₁ * A ≤ Real.sqrt s * Real.sqrt s := mul_le_mul h1 up hA.le (Real.sqrt_nonneg _)
      _ = s := Real.mul_self_sqrt s0.le
  · calc C * logSize u M s ^ p ≤ C * (E * s ^ (q / 4)) := mul_le_mul_of_nonneg_left l1 hC
      _ = C * E * s ^ (q / 4) := by ring
      _ ≤ d₁ * c * s ^ q := m4
      _ = d₁ * (c * s ^ q) := by ring
      _ ≤ d₁ * A := mul_le_mul_of_nonneg_left low hd.le
  · have h1 : Real.sqrt c * s ^ (q / 2) ≤ Real.sqrt A := by
      refine Real.le_sqrt_of_sq_le ?_
      have : (s ^ (q / 2)) ^ 2 = s ^ q := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul s0.le]; congr 1; push_cast; ring
      rw [mul_pow, Real.sq_sqrt hc.le, this]
      exact low
    calc C * Real.sqrt (a₁ * A) * logSize u M s ^ p
        ≤ C * Real.sqrt (a₁ * A) * (E * s ^ (q / 4)) :=
          mul_le_mul_of_nonneg_left l1 (by positivity)
      _ = C * Real.sqrt a₁ * E * s ^ (q / 4) * Real.sqrt A := by rw [Real.sqrt_mul ha.le]; ring
      _ ≤ h₁ * Real.sqrt c * s ^ (q / 2) * Real.sqrt A :=
          mul_le_mul_of_nonneg_right m5 (Real.sqrt_nonneg _)
      _ = h₁ * (Real.sqrt c * s ^ (q / 2)) * Real.sqrt A := by ring
      _ ≤ h₁ * Real.sqrt A * Real.sqrt A :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hh.le) (Real.sqrt_nonneg _)
      _ = h₁ * A := by rw [mul_assoc, Real.mul_self_sqrt hA.le]
  · have h1 : (s ^ q) ^ (1 / q) = s := by
      rw [← Real.rpow_mul s0.le, mul_one_div_cancel hq.ne', Real.rpow_one]
    have h2 : Real.exp (-3 * (d₁ * A)) ≤ Real.exp (-(3 * d₁ * c) * s ^ q) := by
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left low hd.le
      linarith
    rw [h1, ← mul_assoc] at m6
    exact (mul_le_mul_of_nonneg_left h2 (mul_nonneg hM s0.le)).trans m6.le

section Sites

variable {z R : ℝ}

lemma near_finite (z R : ℝ) : (sitesNear z R).Finite :=
  (Set.finite_Icc ⌈z - R⌉ ⌊z + R⌋).subset fun i hi => by
    have h := abs_le.1 (show |(i:ℝ) - z| ≤ R from hi)
    exact ⟨Int.ceil_le.2 (by linarith), Int.le_floor.2 (by linarith)⟩

lemma near_card (z : ℝ) (hR : 0 ≤ R) : ((near_finite z R).toFinset.card : ℝ) ≤ 2 * R + 1 := by
  have h1 : (near_finite z R).toFinset ⊆ Finset.Icc ⌈z - R⌉ ⌊z + R⌋ := fun i hi => by
    have h := abs_le.1 (show |(i:ℝ) - z| ≤ R from (near_finite z R).mem_toFinset.1 hi)
    exact Finset.mem_Icc.2 ⟨Int.ceil_le.2 (by linarith), Int.le_floor.2 (by linarith)⟩
  have h2 : ((near_finite z R).toFinset.card : ℝ) ≤ ((⌊z + R⌋ + 1 - ⌈z - R⌉).toNat : ℝ) := by
    exact_mod_cast (Finset.card_le_card h1).trans_eq (Int.card_Icc _ _)
  refine h2.trans ?_
  have h3 : (((⌊z + R⌋ + 1 - ⌈z - R⌉).toNat : ℤ) : ℝ) = ((max (⌊z + R⌋ + 1 - ⌈z - R⌉) 0 : ℤ) : ℝ) :=
    by rw [Int.toNat_eq_max]
  rw [Int.cast_natCast] at h3
  rw [h3]
  push_cast
  refine max_le ?_ (by linarith)
  linarith [Int.floor_le (z + R), Int.le_ceil (z - R)]

end Sites

/-- The scale does not decrease in the age. -/
lemma scale_mono {S : Type*} [MeasurableSpace S] {X : Diagram S} {s t A B : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (hA : IsScale X s A) (hB : IsScale X t B) : A ≤ B := by
  by_contra hn
  have hlt : B < A := not_le.1 hn
  have hB0 : 0 < B := by linarith [hB.1]
  have hA0 : 0 < A := by linarith
  have hr : B / A ≤ 1 := (div_le_one hA0).2 hlt.le
  have h := (sticky_speed X).1.2 (mem_univ (1 / B)) (mem_univ 0) (div_nonneg hB0.le hA0.le)
    (sub_nonneg.2 hr) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero] at h
  rw [show B / A * (1 / B) = 1 / A by field_simp] at h
  have h' : kappa X.speed (1 / A) ≤ B / A * kappa X.speed (1 / B) := by unfold kappa; linarith
  have e1 : s * kappa X.speed (1 / A) = A := hA.2
  have e2 : t * kappa X.speed (1 / B) = B := hB.2
  have h1 : A ≤ B / A * B := by
    calc A = s * kappa X.speed (1 / A) := e1.symm
      _ ≤ t * (B / A * kappa X.speed (1 / B)) :=
        mul_le_mul hst h' (gap_nonneg X _) (hs.trans hst)
      _ = B / A * (t * kappa X.speed (1 / B)) := by ring
      _ = _ := by rw [e2]
  rw [div_mul_eq_mul_div, le_div_iff₀ hA0] at h1
  nlinarith

end TetrominoDeposition.Mix.Repeated
