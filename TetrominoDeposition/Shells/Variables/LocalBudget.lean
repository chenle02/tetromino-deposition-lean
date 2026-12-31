/-
Le Chen. Both logarithms and the allowable shell variable use the same scale. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Variables.LocalSize

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

variable {S : Scales} {v : ℝ → ℝ} {T A h u ρ Z x D : ℝ} {j m N : ℕ} {I : Band}

lemma range_powers (s : S.Physical v) (c : Scope S j N T A)
    (hI : span I ≤ A^N*T) (hh : max 1 h ≤ span I)
    {l : ℕ} (hA : A^N ≤ D^l) (hr : relative T h ≤ D^l) :
    max (span I / radius j) (radius j / span I) ≤ D^(l+l) ∧
      span I / max 1 h ≤ D^(l+l) ∧
      A^N * S.W T / S.errW (span I) ≤ D^(l+l) := by
  have h0 := c.nonneg s
  have hT : 0 < T := h0.1
  have hA0 : 0 < A := h0.2
  have hpos := (pow_pos hA0 N).trans_le hA
  have h1 : T ≤ D^l * span I :=
    (div_le_iff₀ (span_pos _)).mp ((div_le_div_of_nonneg_left hT.le (by positivity) hh).trans hr)
  have h2 := (mul_le_mul_of_nonneg_right hA hT.le)
  rw [pow_add]
  refine ⟨max_le ((div_le_iff₀ (radius_pos _)).mpr ?_) ((div_le_iff₀ (span_pos _)).mpr ?_),
    (div_le_iff₀ (by positivity)).mpr ?_,(div_le_iff₀ (s.errW_pos _)).mpr ?_⟩
  · rw [mul_assoc]
    exact hI.trans (h2.trans (mul_le_mul_of_nonneg_left
      (c.small.trans (mul_le_mul_of_nonneg_right hA (radius_pos _).le)) hpos.le))
  · rw [mul_assoc]
    exact c.large.trans (h2.trans (mul_le_mul_of_nonneg_left h1 hpos.le))
  · rw [mul_assoc]
    exact hI.trans (h2.trans (mul_le_mul_of_nonneg_left
      ((div_le_iff₀ (by positivity : 0 < max 1 h)).mp hr) hpos.le))
  · rw [mul_assoc]
    rcases le_total h T with h'|h'
    · exact mul_le_mul hA ((s.frozen_width c.ht h' hh).trans
        (mul_le_mul_of_nonneg_right hr (s.errW_pos _).le)) (s.W_pos hT).le hpos.le
    · exact mul_le_mul hA ((s.W_mono hT ((h'.trans ((le_max_right 1 h).trans hh)).trans
        (le_max_right _ _))).trans (le_mul_of_one_le_left (s.errW_pos _).le
          ((one_le_pow₀ c.ha).trans hA))) (s.W_pos hT).le hpos.le

lemma slow_rate (hρ : 0 < ρ) (hZ : 1 ≤ Z)
    {l : ℕ} (hl : (l:ℝ) * ρ ≤ 1)
    (hd : 1 ≤ D) (hi : max (span I / radius j) (radius j / span I) ≤ D^l) :
    allowance ρ Z I j ≤ Z * D := by
  have hi' := div_pos (span_pos I) (radius_pos j)
  unfold allowance
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hZ)
  refine (Real.rpow_le_rpow (le_max_of_le_left hi'.le) hi hρ.le).trans ?_
  rw [← Real.rpow_natCast_mul (zero_le_one.trans hd)]
  exact (Real.rpow_le_rpow_of_exponent_le hd hl).trans (Real.rpow_one _).le

lemma scale_log (hd : 1 ≤ D) {l : ℕ} (hx : 0 ≤ x) (h : x ≤ D^l) :
    Real.log (2+x) ≤ (3+(l:ℝ))*D := by
  have hpos := zero_lt_one.trans_le hd
  have h1 : 2+x ≤ 3*D^l := by linarith [one_le_pow₀ (n:=l) hd]
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at h2
  linarith [Real.log_le_self (show 0 ≤ (3:ℝ) by norm_num),
    mul_le_mul_of_nonneg_left (Real.log_le_self hpos.le) (Nat.cast_nonneg (α:=ℝ) l)]

end TetrominoDeposition.Shells.Variables
