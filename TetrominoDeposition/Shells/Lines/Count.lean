/-
Le Chen. The number of panels. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.ScaleRatios
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set Filter

namespace TetrominoDeposition.Shells.Lines

open Variables (Scales)

/-- A power of log(2K) is below any fixed fraction of a power of K. -/
theorem log_small {a : ℝ} (ha : 0 < a) (m : ℕ) (C : ℝ) {e : ℝ} (he : 0 < e) :
    ∀ᶠ K : ℕ in atTop, C*(1+Real.log (2*K))^m ≤ e*(K:ℝ)^a := by
  have h := (isLittleO_log_rpow_rpow_atTop (m:ℝ) ha).tendsto_div_nhds_zero
  have hc : 0 < e/((|C|+1)*4^m) := by positivity
  have hK := h.eventually_lt_const hc
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hK,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (Real.exp 1))] with K h₁ h₂
  have hK₀ : (0:ℝ) < K := (Real.exp_pos 1).trans_le h₂
  have hl : 1 ≤ Real.log K := by rwa [Real.le_log_iff_exp_le hK₀]
  have hp : 0 < (K:ℝ)^a := Real.rpow_pos_of_pos hK₀ a
  rw [Real.rpow_natCast,div_lt_iff₀ hp] at h₁
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith only [this]
  have hs : 1+Real.log (2*K) ≤ 4*Real.log K := by
    rw [Real.log_mul (by norm_num) hK₀.ne']
    linarith only [h2,hl]
  have hn : 0 ≤ 1+Real.log (2*K) := by
    rw [Real.log_mul (by norm_num) hK₀.ne']
    linarith only [Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num),hl]
  have hb := pow_le_pow_left₀ hn hs m
  rw [mul_pow] at hb
  have hC : C ≤ |C|+1 := by linarith only [le_abs_self C]
  calc C*(1+Real.log (2*K))^m ≤ (|C|+1)*(4^m*Real.log K^m) :=
        mul_le_mul hC hb (pow_nonneg hn m) (by positivity)
    _ = (|C|+1)*4^m*Real.log K^m := by ring
    _ ≤ (|C|+1)*4^m*(e/((|C|+1)*4^m)*(K:ℝ)^a) :=
        mul_le_mul_of_nonneg_left h₁.le (by positivity)
    _ = e*(K:ℝ)^a := by field_simp

/-- All errors of size a power of log(2K) in one panel are a small part of b(r), after K
and then r. The strip has length d r and K panels. -/
theorem panel_small {S : Scales} {v : ℝ → ℝ} (hS : S.Physical v) {d e : ℝ} (hd : 0 < d)
    (hd' : d ≤ 1) (m : ℕ) (C : ℝ) (he : 0 < e) :
    ∀ᶠ K : ℕ in atTop, 0 < K ∧ ∀ r : ℝ, S.t₀ ≤ d*r/K →
      C*(1+Real.log (2*K))^m*S.B (d*r/K) ≤ e*S.B r := by
  have hR := hS.R_pos
  filter_upwards [log_small hS.a_pos m C (div_pos he hR),eventually_gt_atTop 0] with K hK hK₀
  refine ⟨hK₀,fun r hr => ?_⟩
  have hk : (0:ℝ) < K := by exact_mod_cast hK₀
  have hk₁ : (1:ℝ) ≤ K := by exact_mod_cast hK₀
  have hs := hS.t₀_pos.trans_le hr
  have hdr : 0 < d*r := by
    have := mul_pos hs hk
    rwa [div_mul_cancel₀ _ hk.ne'] at this
  have hr₀ : 0 < r := (mul_pos_iff_of_pos_left hd).1 hdr
  have hle : d*r/K ≤ r := (div_le_self hdr.le hk₁).trans (mul_le_of_le_one_left hr₀.le hd')
  have h := hS.lowerRatio hr hle
  have hq : (K:ℝ)^S.a ≤ (r/(d*r/K))^S.a := by
    refine Real.rpow_le_rpow hk.le ?_ hS.a_pos.le
    rw [show r/(d*r/K) = K/d by field_simp]
    exact le_div_self hk.le hd hd'
  have hB := hS.pos _ hs
  have h₁ := mul_le_mul_of_nonneg_right hK hB.le
  have h₂ := (mul_le_mul_of_nonneg_right hq hB.le).trans h
  have h₃ := mul_le_mul_of_nonneg_left h₂ (div_pos he hR).le
  have h₄ : e/S.R*(S.R*S.B r) = e*S.B r := by field_simp
  linarith only [h₁,h₃,h₄]

end TetrominoDeposition.Shells.Lines
