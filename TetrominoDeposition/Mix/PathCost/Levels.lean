/-
Le Chen. L:mix-a33, for E:mix-45: φ up to a constant multiple of the
velocity of an age, the last halving of an age below a velocity, and the starts of an interval
in bins.
-/
module

public import TetrominoDeposition.Mix.PathCost.Dual
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix.PathCost

open Shells.Dual (Standing phi values u_eq)
open Shells.Dual.Standing (m₀ K one_le_m₀)
open Shells.Variables (Scales kappa)

section Levels

variable {S : Scales} {v : ℝ → ℝ} (h : Standing S v)
include h

lemma u_half {r : ℝ} (hr : 0 < r) : S.u (r/2) ≤ 2 * S.u r := by
  have h1 := h.B_pos (half_pos hr)
  have h2 := h.B_mono (half_pos hr) (half_le_self hr.le)
  have h3 := pow_le_pow_left₀ h1.le h2 2
  have h4 : S.u (r/2) = 2 * (S.B (r/2) ^ 2 / r) := by
    rw [u_eq]
    field_simp
  rw [h4, u_eq]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h3 hr.le) zero_le_two

/-- The cost of the age r at a velocity of at most Q times that of r is at most a constant times
the scale of r. The velocity may be larger than that of r if a first age T ≤ r reaches it. -/
lemma cost_upto {Q T r q : ℝ} (hQ : 1 ≤ Q) (hT : S.t₀ * m₀ S ≤ T) (hTr : T ≤ r) (hq : 0 ≤ q)
    (hqT : q ≤ S.u T) (hqr : q ≤ Q * S.u r) :
    r * phi v q ≤ K S * (Q * S.R ^ 2) ^ (1 - 2 * S.b)⁻¹ * S.B r := by
  have hR := h.R_pos
  have hR1 := h.physical.R_ge
  have hb : 0 < 1 - 2 * S.b := by linarith [h.b_lt]
  have hK := h.K_pos
  have hT0 := h.t₀_pos.trans_le (first_le h hT)
  have hr0 := hT0.trans_le hTr
  have hB := h.B_pos hr0
  have hk1 : 1 ≤ Q * S.R ^ 2 := one_le_mul_of_one_le_of_one_le hQ (one_le_pow₀ hR1)
  set k := (Q * S.R ^ 2) ^ (1 - 2 * S.b)⁻¹ with hk
  have hk0 : 1 ≤ k := Real.one_le_rpow hk1 (inv_nonneg.2 hb.le)
  obtain ⟨hbd, -, hhi, -⟩ := h.comparison_at (hT.trans hTr)
  rcases le_or_gt q (S.u r) with hle | hlt
  · have h1 := (h.phi_mono hq hle hbd).2.trans hhi
    calc r * phi v q ≤ r * (K S * S.B r / r) := mul_le_mul_of_nonneg_left h1 hr0.le
      _ = K S * 1 * S.B r := by field_simp
      _ ≤ _ := by gcongr
  · have hq0 : 0 < q := (h.u_pos hr0).trans hlt
    obtain ⟨s, hs, rfl⟩ := h.exists_u_eq (first_le h hT) hq0 hqT
    have hs0 := hT0.trans_le hs
    have hsr : s ≤ r := by
      by_contra! hrs
      exact hlt.not_ge (h.u_anti ((first_le h hT).trans hTr) hrs.le)
    have hBs := h.B_pos hs0
    have hrat := (h.physical.ratios s r ((first_le h hT).trans hs) hsr).2.1
    have hx : 1 ≤ r / s := (one_le_div hs0).2 hsr
    have hx0 : 0 < r / s := one_pos.trans_le hx
    have h1 : r / s ≤ Q * (S.B r / S.B s) ^ 2 := by
      rw [u_eq, u_eq] at hqr
      have h2 := (div_le_iff₀ hs0).1 hqr
      rw [div_pow, div_le_iff₀ hs0, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have h3 := mul_le_mul_of_nonneg_left h2 hr0.le
      have h4 : r * (Q * (S.B r ^ 2 / r) * s) = Q * S.B r ^ 2 * s := by field_simp
      linarith
    have h2 : r / s ≤ Q * S.R ^ 2 * (r/s) ^ (2 * S.b) := by
      refine h1.trans ?_
      have h3 := pow_le_pow_left₀ (div_pos hB hBs).le hrat 2
      rw [mul_pow, ← Real.rpow_natCast ((r/s) ^ S.b), ← Real.rpow_mul hx0.le] at h3
      rw [mul_assoc, mul_comm 2 S.b]
      exact mul_le_mul_of_nonneg_left (by simpa using h3) (by linarith)
    have h3 : (r/s) ^ (1 - 2 * S.b) ≤ Q * S.R ^ 2 := by
      rw [Real.rpow_sub hx0, Real.rpow_one]
      exact (div_le_iff₀ (Real.rpow_pos_of_pos hx0 _)).2 h2
    have h4 : r / s ≤ k := by
      have h5 := Real.rpow_le_rpow (Real.rpow_nonneg hx0.le _) h3 (inv_nonneg.2 hb.le)
      rwa [← Real.rpow_mul hx0.le, mul_inv_cancel₀ hb.ne', Real.rpow_one] at h5
    obtain ⟨-, -, hhs, -⟩ := h.comparison_at (hT.trans hs)
    calc r * phi v (S.u s) ≤ r * (K S * S.B s / s) := mul_le_mul_of_nonneg_left hhs hr0.le
      _ = K S * (r / s) * S.B s := by ring
      _ ≤ K S * k * S.B r := by
        have h6 := h.B_mono hs0 hsr
        gcongr

/-- The last halving of the age t whose velocity, times Q, is at most q. -/
lemma last_level {Q T s t q : ℝ} (hQ : 1 ≤ Q) (hT : S.t₀ ≤ T) (hs : 2 * T ≤ s) (ht : T ≤ t)
    (hqs : q ≤ S.u s) (hq : Q * S.u t ≤ q) :
    ∃ i : ℕ, T ≤ t / 2 ^ i ∧ Q * S.u (t / 2 ^ i) ≤ q ∧ q ≤ 2 * Q * S.u (t / 2 ^ i) := by
  have hT0 := h.t₀_pos.trans_le hT
  let P : ℕ → Prop := fun i => T ≤ t / 2 ^ i ∧ Q * S.u (t / 2 ^ i) ≤ q
  have h0 : P 0 := by simpa [P] using ⟨ht, hq⟩
  have h1 : ∃ i, ¬ P i := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (t / T) (one_lt_two (α := ℝ))
    refine ⟨n, fun hP => ?_⟩
    have h2 := (le_div_iff₀ (by positivity)).1 hP.1
    rw [div_lt_iff₀ hT0] at hn
    linarith
  obtain ⟨i, hi, hi'⟩ : ∃ i, P i ∧ ¬ P (i+1) := by
    by_contra! hc
    obtain ⟨n, hn⟩ := h1
    exact hn (Nat.rec h0 (fun i hi => hc i hi) n)
  have hr0 := hT0.trans_le hi.1
  have hu := h.u_pos hr0
  refine ⟨i, hi.1, hi.2, ?_⟩
  have he : t / 2 ^ (i+1) = t / 2 ^ i / 2 := by rw [pow_succ, div_div]
  rcases le_or_gt T (t / 2 ^ (i+1)) with h2 | h2
  · have h3 : q < Q * S.u (t / 2 ^ (i+1)) := not_le.1 fun hle => hi' ⟨h2, hle⟩
    rw [he] at h3
    have h4 := mul_le_mul_of_nonneg_left (u_half h hr0) (zero_le_one.trans hQ)
    linarith
  · rw [he] at h2
    have h3 := hqs.trans (h.u_anti (hT.trans hi.1) (by linarith : t / 2 ^ i ≤ s))
    have h4 := mul_le_mul_of_nonneg_right hQ hu.le
    linarith

end Levels

/-- An interval of length V ≤ N W is covered by N + 1 intervals of length W. -/
lemma starts_cover {W V : ℝ} (hW : 0 < W) (z : ℝ) (N : ℕ) (hV : V ≤ N * W) :
    ∃ F : Finset ℝ, F.card ≤ N + 1 ∧ ∀ y : ℝ, |y - z| ≤ V/2 → ∃ c ∈ F, c ≤ y ∧ y ≤ c + W := by
  classical
  refine ⟨(Finset.range (N+1)).image fun k : ℕ => z - V/2 + k * W,
    Finset.card_image_le.trans (Finset.card_range _).le, fun y hy => ?_⟩
  obtain ⟨h1, h2⟩ := abs_le.1 hy
  have h3 : 0 ≤ (y - z + V/2) / W := div_nonneg (by linarith) hW.le
  refine ⟨_, Finset.mem_image.2 ⟨⌊(y - z + V/2) / W⌋₊, ?_, rfl⟩, ?_, ?_⟩
  · refine Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.floor_le_of_le ?_))
    rw [div_le_iff₀ hW]
    linarith
  · have h4 := (le_div_iff₀ hW).1 (Nat.floor_le h3)
    linarith
  · have h4 := (div_lt_iff₀ hW).1 (Nat.lt_floor_add_one ((y - z + V/2) / W))
    linarith

end TetrominoDeposition.Mix.PathCost
