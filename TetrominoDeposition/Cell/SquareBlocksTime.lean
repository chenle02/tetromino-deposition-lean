/-
Le Chen. The time at which the width is of the order of l m^(1/4). Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.PhysicalScaleTarget
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Filter Set

namespace TetrominoDeposition.Cell.SquareBlocksProof

/-- The first integer time with B² ≥ l m^(1/4) is late, has B² ≤ 2l m^(1/4), and is
at most a fixed power of m. -/
lemma time_choice {v B : ℝ → ℝ} (hB : PhysicalScaleProps v B)
    (hg : ∃ a c t₀ : ℝ, 0 < a ∧ 0 < c ∧ ∀ t, t₀ ≤ t → c * t ^ a ≤ B t) (K : ℕ) (t₁ : ℝ) :
    ∃ q m₁ : ℕ, 1 ≤ m₁ ∧ ∀ m : ℕ, m₁ ≤ m → ∀ l : ℕ, 1 ≤ l → l ≤ m ^ K →
      ∃ s : ℕ, 1 ≤ s ∧ t₁ ≤ s ∧ (l:ℝ) * (m:ℝ) ^ ((1:ℝ)/4) ≤ B s ^ 2 ∧
        B s ^ 2 ≤ 2 * ((l:ℝ) * (m:ℝ) ^ ((1:ℝ)/4)) ∧ s ≤ m ^ q := by
  obtain ⟨hpos, -, hmono, hlim, -, hratio⟩ := hB
  obtain ⟨a, c, t₀, ha, hc, hg⟩ := hg
  obtain ⟨T, hT1, hT2, hT3⟩ : ∃ T : ℕ, 1 ≤ T ∧ t₁ ≤ T ∧ t₀ ≤ T :=
    ⟨max 1 (max ⌈t₁⌉₊ ⌈t₀⌉₊), le_max_left _ _,
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans (le_max_right _ _)),
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans (le_max_right _ _))⟩
  set r : ℝ := ((K:ℝ) + 2) / (2 * a) with hr
  have r0 : 0 < r := by positivity
  obtain ⟨m₂, hm₂⟩ := exists_nat_gt ((B (T+1)) ^ 8)
  obtain ⟨m₃, hm₃⟩ := exists_nat_gt (1 / c ^ 2)
  refine ⟨⌈r⌉₊ + 1, max 2 (max m₂ m₃), (by norm_num : 1 ≤ 2).trans (le_max_left _ _), ?_⟩
  intro m hm l hl hlm
  have hm2 : 2 ≤ m := (le_max_left _ _).trans hm
  have m2 : (2:ℝ) ≤ m := by exact_mod_cast hm2
  have m0 : (0:ℝ) < m := by linarith
  have l1 : (1:ℝ) ≤ l := by exact_mod_cast hl
  have hb8 : (B (T+1)) ^ 8 < m := hm₂.trans_le
    (by exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans hm))
  have hc2 : 1 / c ^ 2 < m := hm₃.trans_le
    (by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hm))
  set w : ℝ := (l:ℝ) * (m:ℝ) ^ ((1:ℝ)/4) with hw
  have p0 : 0 < (m:ℝ) ^ ((1:ℝ)/4) := Real.rpow_pos_of_pos m0 _
  have w0 : 0 < w := by positivity
  have hBT : 0 < B (T+1) := hpos _ (by positivity)
  -- the width at the fixed threshold is too small
  have hlow : B (T+1) ^ 2 < w := by
    have h1 : B (T+1) ^ 2 < (m:ℝ) ^ ((1:ℝ)/4) := by
      have := Real.rpow_lt_rpow (by positivity) hb8 (show (0:ℝ) < 1/4 by norm_num)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hBT.le] at this
      norm_num at this ⊢
      exact this
    exact h1.trans_le (le_mul_of_one_le_left p0.le l1)
  have hex : ∃ s : ℕ, 1 ≤ s ∧ w ≤ B s ^ 2 := by
    have h := (hlim.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (max 1 w)
    obtain ⟨s, hs, hs1⟩ := (h.and (eventually_ge_atTop 1)).exists
    simp only [Function.comp] at hs
    have h1 := (le_max_left _ _).trans hs
    have h2 := (le_max_right _ _).trans hs
    exact ⟨s, hs1, by nlinarith⟩
  classical
  set s := Nat.find hex with hsdef
  obtain ⟨hs1, hsw⟩ := Nat.find_spec hex
  rw [← hsdef] at hs1 hsw
  have hsT : T + 1 < s := by
    by_contra! hle
    have h1 : B s ≤ B (T+1) := hmono (show (0:ℝ) < s by exact_mod_cast hs1)
      (show (0:ℝ) < (T:ℝ)+1 by positivity) (by exact_mod_cast hle)
    have h2 := pow_le_pow_left₀ (hpos s (by exact_mod_cast hs1)).le h1 2
    linarith
  obtain ⟨k, hk⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  have hkT : T + 1 ≤ k := by omega
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have k0 : (0:ℝ) < k := by linarith
  have hsk : (s:ℝ) = k + 1 := by rw [hk]; push_cast; ring
  have hBk := hpos k k0
  have hkw : B k ^ 2 < w := by
    have := Nat.find_min hex (show k < Nat.find hex by omega)
    push Not at this
    exact this (by omega)
  have hup : B s ^ 2 ≤ 2 * w := by
    have h1 := (div_le_iff₀ hBk).mp (hratio k s k0 (by rw [hsk]; linarith))
    have h2 := pow_le_pow_left₀ (hpos s (by rw [hsk]; linarith)).le h1 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h2
    have h3 : (s:ℝ) / k ≤ 2 := by rw [div_le_iff₀ k0, hsk]; linarith
    calc _ ≤ (s:ℝ) / k * B k ^ 2 := h2
      _ ≤ 2 * w := mul_le_mul h3 hkw.le (by positivity) (by norm_num)
  have hkT' : (T:ℝ) + 1 ≤ k := by exact_mod_cast hkT
  refine ⟨s, hs1, by rw [hsk]; linarith, hsw, hup, ?_⟩
  -- the time is at most a power of m
  have hwm : w ≤ (m:ℝ) ^ ((K:ℝ) + 1) := by
    have h1 : (l:ℝ) ≤ (m:ℝ) ^ (K:ℝ) := by rw [Real.rpow_natCast]; exact_mod_cast hlm
    rw [Real.rpow_add m0]
    exact mul_le_mul h1 (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
      p0.le (by positivity)
  have hkpow : (k:ℝ) ^ (2 * a) ≤ (m:ℝ) ^ ((K:ℝ) + 2) := by
    have h1 := hg k (by linarith)
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    have h3 : ((k:ℝ) ^ a) ^ 2 = (k:ℝ) ^ (2 * a) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul k0.le]; norm_num [mul_comm]
    rw [mul_pow, h3] at h2
    have h4 : c ^ 2 * (k:ℝ) ^ (2 * a) ≤ (m:ℝ) ^ ((K:ℝ) + 1) := h2.trans (hkw.le.trans hwm)
    have h5 : (k:ℝ) ^ (2 * a) ≤ 1 / c ^ 2 * (m:ℝ) ^ ((K:ℝ) + 1) := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity), mul_comm]; exact h4
    refine h5.trans ?_
    rw [show (K:ℝ) + 2 = 1 + (K + 1) by ring, Real.rpow_add m0 1 ((K:ℝ) + 1),
      Real.rpow_one]
    exact mul_le_mul_of_nonneg_right hc2.le (by positivity)
  have hkr : (k:ℝ) ≤ (m:ℝ) ^ r := by
    have := Real.rpow_le_rpow (by positivity) hkpow (show 0 ≤ 1 / (2 * a) by positivity)
    rwa [← Real.rpow_mul k0.le, ← Real.rpow_mul m0.le, mul_one_div_cancel (by positivity),
      Real.rpow_one, mul_one_div] at this
  have hkq : (k:ℝ) ≤ (m:ℝ) ^ ⌈r⌉₊ := by
    refine hkr.trans ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil r)
  have : (s:ℝ) ≤ (m:ℝ) ^ (⌈r⌉₊ + 1) := by
    rw [hsk, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left m2 (show (0:ℝ) ≤ (m:ℝ) ^ ⌈r⌉₊ by positivity)]
  exact_mod_cast this

end TetrominoDeposition.Cell.SquareBlocksProof
