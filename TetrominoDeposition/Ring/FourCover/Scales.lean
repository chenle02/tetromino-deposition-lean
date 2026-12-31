/-
Le Chen. The radius factor, the cutting distance and the large-time scale. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.FourCover.Target
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring.FourCover

/-- D₀ beats the logarithm in the box allowance M = K (u + log (2 + D₀)). -/
lemma choose_radius {K u δ : ℝ} (hK : 0 ≤ K) (hu : 0 ≤ u) (hδ : 0 ≤ δ) :
    ∃ D₀ : ℝ, 1 ≤ D₀ ∧ 7 + 8 * (K * (u + Real.log (2 + D₀))) + 4 * δ ≤ D₀ := by
  set A := 7 + 4 * δ + 8 * K * u
  set y := A + 16 * K + 2
  have hA : 7 ≤ A := by have := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) hK) hu; linarith
  have hy : 9 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  refine ⟨y^2 - 2,by nlinarith,?_⟩
  have hlog : Real.log (2 + (y^2 - 2)) ≤ 2 * (y - 1) := by
    rw [show 2 + (y^2 - 2) = y^2 by ring,Real.log_pow]
    have := Real.log_le_sub_one_of_pos hy0
    push_cast
    linarith
  have h1 : 8 * (K * (u + Real.log (2 + (y^2 - 2)))) ≤ 8 * K * u + 16 * K * (y - 1) := by
    have := mul_le_mul_of_nonneg_left hlog hK
    nlinarith
  have h2 : 0 ≤ (A + 2) * (y - 1) := mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- The first ratios force B to exceed 2 after a fixed time. -/
lemma large_scale {B : ℝ → ℝ} {t₀ a R : ℝ} (hr : Box.firstRatios B t₀ a R) (t₁ : ℝ) :
    ∃ S : ℝ, t₀ ≤ S ∧ t₁ ≤ S ∧ ∀ h, S ≤ h → 2 ≤ B h := by
  obtain ⟨ht₀,ha,hR,hpos,_,hrat⟩ := hr
  have hB0 := hpos t₀ le_rfl
  have ht0 : 0 < t₀ := by linarith
  set Y := (2 * R / B t₀) ^ (1 / a)
  have hY0 : 0 ≤ 2 * R / B t₀ := by positivity
  have hYa : Y ^ a = 2 * R / B t₀ := by
    rw [← Real.rpow_mul hY0,one_div_mul_cancel ha.ne',Real.rpow_one]
  refine ⟨max (max t₀ t₁) (t₀ * max 1 Y),(le_max_left _ _).trans (le_max_left _ _),
    (le_max_right _ _).trans (le_max_left _ _),?_⟩
  intro h hS
  have hh : t₀ ≤ h := ((le_max_left _ _).trans (le_max_left _ _)).trans hS
  have hX : max 1 Y ≤ h / t₀ := by
    rw [le_div_iff₀ ht0,mul_comm]
    exact (le_max_right _ _).trans hS
  have hYh : Y ≤ h / t₀ := (le_max_right _ _).trans hX
  have hpow : 2 * R / B t₀ ≤ (h / t₀) ^ a := by
    rw [← hYa]
    exact Real.rpow_le_rpow (by positivity) hYh ha.le
  have hq := (hrat t₀ h le_rfl hh).1
  have h1 : 2 / B t₀ ≤ B h / B t₀ := by
    refine le_trans ?_ hq
    rw [le_div_iff₀ (by linarith)]
    calc 2 / B t₀ * R = 2 * R / B t₀ := by ring
      _ ≤ _ := hpow
  rwa [div_le_div_iff_of_pos_right hB0] at h1

end TetrominoDeposition.Ring.FourCover
