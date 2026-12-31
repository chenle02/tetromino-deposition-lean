/-
Le Chen. Fix the uniform bounds before the scale and centre. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Common.LevelChoice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Common

open Cell (AxisZ)
open Variables (Scales)

variable {Ω : Type*} [MeasurableSpace Ω] (D : Supply Ω)

private lemma short_error (A : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, Real.exp (-(A+1)*k) ≤ δ * Real.exp (-A*k) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (-Real.log δ))] with k hk
  rw [show -(A+1)*k = -(k:ℝ) + -A*k by ring,Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  exact (Real.le_log_iff_exp_le hd).mp (by linarith only [hk])

lemma select_levels {m ξ : ℝ} (hm : 1 ≤ m) (hξ : 0 < ξ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ r : ℝ in atTop,
      4 ≤ D.S.W r ∧ 0 < D.S.B r ∧
      ∃ b L : ℝ, 0 < b ∧ b ≤ r/2 ∧ L ≤ K*D.S.B r ∧
      ∀ u y : ℝ, ∃ h, 2*m*D.S.B r ≤ h ∧ h ≤ L ∧
        Fit D.μ (D.v 0) (D.S.B r) (D.S.W r) m ξ K u y b L h := by
  let δ := min 1 (ξ/4)
  have hd : 0 < δ := by unfold δ; positivity
  have he : 2*δ ≤ ξ/2 := by linarith only [show δ ≤ ξ/4 from min_le_right _ _]
  obtain ⟨A,ha,hg⟩ := band_gain D
  obtain ⟨C,d,hC,hD,hp⟩ := band_penalty D (A+1)
  obtain ⟨M,hM,ht⟩ := start_tail D.pres (D.reg.mono fun _ h => h.1) D.physical
    D.costs (show 0 < δ/20000 by positivity)
  obtain ⟨k,hk,hp',hg',hz,hr⟩ := ((eventually_ge_atTop (1:ℕ)).and
    (hp.and ((hg d hD).and ((short_error A hd).and
      (choose_level ha hM hD hm hd (show δ ≤ 1 from min_le_left _ _)))))).exists
  obtain ⟨T,hT⟩ := eventually_atTop.1 (hp'.and hg')
  let K := max 1 (max (C*Real.sqrt ((k:ℝ)/d)) (Real.exp (A*k)))
  have hK : K⁻¹ ≤ Real.exp (-A*k) := by
    rw [neg_mul,Real.exp_neg]
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨K,le_max_left _ _,?_⟩
  filter_upwards [ht,choose_width D.physical hD hk T,eventually_gt_atTop 0,
    Interior.sep_width D.physical (show (0:ℝ) < 4⁻¹ by norm_num)] with r ht' hw hr₀ hw'
  obtain ⟨s,hs,hs₀,hb,hw,heq⟩ := hw
  have hW : 4 ≤ D.S.W r := by linarith only [hw']
  have hB := D.physical.pos r hr₀
  have hb' : 0 < k*s := mul_pos (Nat.cast_pos.mpr hk) hs₀
  have hlow := mul_pos (Nat.cast_pos.mpr hk) (D.physical.pos s hs₀)
  have hL : C*k*D.S.B s = C*Real.sqrt ((k:ℝ)/d)*D.S.B r := by rw [mul_assoc,heq,mul_assoc]
  refine ⟨hW,hB,k*s,C*k*D.S.B s,hb',hb,?_,?_⟩
  · rw [hL]
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hB.le
  intro u y
  refine choose_at D hr hb' hW hB hm hd he (heq ▸ hlow) ?_ hM hK
    (ht' _ hb' hb u y) ?_ ?_
  · rw [← heq,mul_assoc]
    exact le_mul_of_one_le_left hlow.le hC
  · rw [hw,← heq]
    exact (hT s hs).2 u y
  · rw [hw]
    exact ((hT s hs).1 u y).trans hz

end TetrominoDeposition.Shells.Common
