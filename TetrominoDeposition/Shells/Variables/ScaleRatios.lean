/-
Le Chen. Scale comparisons and the width. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.TotalUpper

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

namespace Scales.Physical
variable {S : Scales} {v : ℝ → ℝ} (s : S.Physical v) {T t h r u : ℝ}
include s

lemma t₀_pos : 0 < S.t₀ := zero_lt_one.trans_le s.t₀_ge
lemma R_pos : 0 < S.R := zero_lt_one.trans_le s.R_ge
lemma b_pos : 0 < S.b := s.a_pos.trans s.ab
lemma W_pos (h : 0 < T) : 0 < S.W T := pow_pos (s.pos T h) 2

lemma W_mono (h : 0 < t) (hl : t ≤ T) : S.W t ≤ S.W T :=
  pow_le_pow_left₀ (s.pos t h).le (s.mono (mem_Ioi.mpr h) (mem_Ioi.mpr (h.trans_le hl)) hl) _

lemma upperRatio (ht : S.t₀ ≤ t) (hl : t ≤ T) :
    S.B T ≤ S.R * (T/t)^S.b * S.B t :=
  (div_le_iff₀ (s.pos t (s.t₀_pos.trans_le ht))).mp (s.ratios t T ht hl).2.1

lemma lowerRatio (ht : S.t₀ ≤ t) (hl : t ≤ T) :
    (T/t)^S.a * S.B t ≤ S.R * S.B T := by
  have hb := s.pos t (s.t₀_pos.trans_le ht)
  have h := (le_div_iff₀ hb).mp (s.ratios t T ht hl).1
  rw [div_mul_eq_mul_div] at h
  exact (div_le_iff₀' s.R_pos).mp h

lemma upperWidth (ht : S.t₀ ≤ t) (hl : t ≤ T) :
    S.W T ≤ (T/t) * S.W t := by
  have ht' := s.t₀_pos.trans_le ht
  have hT := ht'.trans_le hl
  have h := (s.ratios t T ht hl).2.2
  have h' := pow_le_pow_left₀ (div_nonneg (s.pos T hT).le (s.pos t ht').le) h 2
  rw [Real.sq_sqrt (by positivity),div_pow] at h'
  exact (div_le_iff₀ (s.W_pos ht')).mp h'

lemma smallWidth (ht : S.t₀ ≤ t) (hl : t ≤ T) :
    S.W T ≤ (S.R * (T/t)^S.b)^2 * S.W t := by
  rw [Scales.W,width,Scales.W,width,← mul_pow]
  exact pow_le_pow_left₀ (s.pos T ((s.t₀_pos.trans_le ht).trans_le hl)).le
    (s.upperRatio ht hl) _

lemma errW_pos (u : ℝ) : 0 < S.errW u := s.W_pos (s.t₀_pos.trans_le (le_max_left _ _))
lemma errB_pos (u : ℝ) : 0 < S.errB u := s.pos _ (s.t₀_pos.trans_le (le_max_left _ _))

lemma frozen_width (hT : S.t₀ ≤ T) (hl : h ≤ T) (hu : max 1 h ≤ u) :
    S.W T ≤ T / max 1 h * S.errW u := by
  have ht := s.t₀_pos.trans_le hT
  have h2 : max 1 h ≤ max S.t₀ h := max_le_max s.t₀_ge le_rfl
  have h3 : max S.t₀ h ≤ max S.t₀ u := max_le_max le_rfl ((le_max_right _ _).trans hu)
  refine (s.upperWidth (le_max_left S.t₀ h) (max_le hT hl)).trans ?_
  exact mul_le_mul (div_le_div_of_nonneg_left ht.le (by positivity) h2)
    (s.W_mono (s.t₀_pos.trans_le (le_max_left _ _)) h3)
    (s.W_pos (s.t₀_pos.trans_le (le_max_left _ _))).le (by positivity)

end Scales.Physical

end TetrominoDeposition.Shells.Variables
