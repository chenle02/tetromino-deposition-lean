/-
Le Chen. Choice of scales for one full block of the smooth comparison. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Gaussian.BlockScaleRound
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Filter
open scoped Topology

namespace TetrominoDeposition.Gaussian

private lemma scale_decay {δ β n h τ : ℝ} (hn : 1 ≤ n) (hδ : β < δ/4) (hb : 0 < β)
    (he : τ = n ^ (-β/300)) (ht : 0 < τ) (hl : τ ^ (301:ℝ) ≤ h) :
    n ^ (-δ) ≤ h^2 * τ := by
  have e : (τ ^ (301:ℝ))^2 * τ = τ ^ (603:ℝ) := by
    rw [← Real.rpow_mul_natCast ht.le, ← Real.rpow_add_one ht.ne']
    norm_num
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Real.rpow_nonneg ht.le (301:ℝ)) hl 2) ht.le)
  rw [e, he, ← Real.rpow_mul (zero_le_one.trans hn)]
  exact Real.rpow_le_rpow_of_exponent_le hn (by linarith only [hδ, hb])

private lemma scale_five {n δ : ℝ} (hn : 0 < n) (hδ : 0 < δ) :
    (5*n) ^ (1-δ) / n ≤ 5 * n ^ (-δ) := by
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 5) hn.le, mul_div_assoc,
    ← Real.rpow_sub_one hn.ne', show 1-δ-1 = -δ by ring]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hn.le _)
  simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 5)
      (show 1-δ ≤ 1 by linarith only [hδ])

private lemma scale_fit {m l n : ℕ} {τ : ℝ} (hn : 0 < (n:ℝ)) (ht : 0 < τ) (hu : τ ≤ 1)
    (hs : Real.sqrt (m*((l:ℝ)/n)) ≤ τ^3) : m*l ≤ n := by
  have hm : (m:ℝ) * ((l:ℝ)/n) ≤ 1 := by
    refine (Real.sqrt_le_iff.mp hs).2.trans ?_
    exact pow_le_one₀ (pow_nonneg ht.le _) (pow_le_one₀ ht.le hu)
  rw [← mul_div_assoc, div_le_iff₀ hn, one_mul] at hm
  exact_mod_cast hm

/-- One threshold suffices for the rounded length, the rounded block count
and all the power estimates used in the smooth comparison. -/
theorem block_scale {δ β : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1/2) (hb : 0 < β)
    (hu : β < min (δ/4) (1/4)) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      let l := ⌊(n:ℝ) ^ (1-β) + 1/2⌋₊
      let h := (l:ℝ) / n
      let m := ⌈h ^ (-(1:ℝ)/2)⌉₊
      let τ := (n:ℝ) ^ (-β/300)
      1 ≤ l ∧ 1 ≤ m ∧ m*l ≤ n ∧ 0 < h ∧ 0 < τ ∧ τ ≤ 1 ∧
      Real.sqrt (m*h) ≤ τ^3 ∧ (m:ℝ)^(-(1:ℝ)/28) ≤ τ^4 ∧
      (n:ℝ)^(-δ) ≤ h^2 * τ ∧ (5*(n:ℝ))^(1-δ) / n ≤ 5 * (n:ℝ)^(-δ) := by
  have hβ : β < δ/4 := hu.trans_le (min_le_left _ _)
  have hβ' : β < 1/4 := by linarith only [hd, hβ]
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(-β/300)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_div] using
      (tendsto_rpow_neg_atTop (show 0 < β/300 by positivity)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually_le_const (show (0:ℝ) < 1/2 by norm_num))
  refine ⟨max 1 N, le_max_left _ _, ?_⟩
  intro n hn l h m τ
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast ((le_max_left _ _).trans hn : 1 ≤ n)
  have hn₀ := zero_lt_one.trans_le hn'
  have hτ : 0 < τ := Real.rpow_pos_of_pos hn₀ _
  have huτ : τ ≤ 1/2 := hN n ((le_max_right _ _).trans hn)
  have ht₁ : τ ≤ 1 := by linarith only [huτ]
  obtain ⟨hl,hlo,hhi⟩ := block_scale_round (τ := τ) hn' hβ' rfl huτ
  have hh : 0 < h := div_pos (Nat.cast_pos.mpr hl) hn₀
  obtain ⟨hm,hs,hpow⟩ := block_scale_ceil hh hτ huτ hhi
  exact ⟨hl, hm, scale_fit (m := m) (l := l) hn₀ hτ ht₁ hs, hh, hτ, ht₁, hs, hpow,
    scale_decay hn' hβ hb rfl hτ hlo, scale_five hn₀ hδ⟩

end TetrominoDeposition.Gaussian
