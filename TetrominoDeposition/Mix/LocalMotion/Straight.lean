/-
Le Chen. Motion test: the straight scores of the last r units are within
ε r of the speed times r. Book, Chapter 19. The deficit of the mean needs ε² r of order
log(2+r); below that size the power of 2+r in front makes the bound trivial.
-/
module

public import TetrominoDeposition.Mix.SlopeRange.WindowTails
public import TetrominoDeposition.Mix.SlopeRange.MeanBias

@[expose] public section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.LocalMotion

open Ages (Diagram)

universe v

/-- One set of constants for all fractions, all slopes up to one, all windows and sites. -/
theorem straight_tail : ∃ A c : ℝ, 1 ≤ A ∧ 0 < c ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (u : ℝ), |u| ≤ 1 →
      ∀ a r ε : ℝ, 0 ≤ a → 1 ≤ r → 0 < ε → ε ≤ 1 → ∀ y : ℤ,
        X.law.real {ω | ε * r < |X.score a r u y ω - r * X.speed u|} ≤
          2 * (2 + r) ^ A * Real.exp (-(c * ε ^ 2 * r)) := by
  obtain ⟨C, hC, hb⟩ := uniform_mean_bias.{v} 1 zero_le_one
  let D := 1 + stickyGain 1
  have hD : 0 < D := by
    have : 0 < stickyGain 1 := by unfold stickyGain; positivity
    unfold D; linarith
  let c := 1 / (16 * D ^ 2)
  have hc : 0 < c := by unfold c; positivity
  let A := 1 + c * (4 * C ^ 2)
  refine ⟨A, c, by unfold A; nlinarith [mul_pos hc (pow_pos hC 2)], hc, ?_⟩
  intro S _ X u hu a r ε ha hr hε hε1 y
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have h2 : 1 ≤ 2 + r := by linarith
  have hl : 0 ≤ Real.log (2 + r) := Real.log_nonneg h2
  have hpow : 1 ≤ (2 + r) ^ A :=
    Real.one_le_rpow h2 (by unfold A; positivity)
  obtain ⟨h0, h1⟩ := hb S X u hu r hr
  by_cases hs : 4 * C ^ 2 * Real.log (2 + r) ≤ ε ^ 2 * r
  · -- the deficit of the mean is at most half of ε r
    have hm : C * Real.sqrt (r * Real.log (2 + r)) ≤ ε * r / 2 := by
      have e : Real.sqrt (r * Real.log (2 + r)) ≤ ε * r / (2 * C) := by
        apply Real.sqrt_le_iff.mpr
        refine ⟨by positivity, ?_⟩
        rw [div_pow, le_div_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hs hr0.le]
      calc C * Real.sqrt (r * Real.log (2 + r)) ≤ C * (ε * r / (2 * C)) :=
            mul_le_mul_of_nonneg_left e hC.le
        _ = ε * r / 2 := by field_simp
    have ht := score_slab_tail_at X zero_le_one hu ha hr0 (z := ε * r / 2) (by positivity) y
    calc X.law.real {ω | ε * r < |X.score a r u y ω - r * X.speed u|} ≤
          X.law.real {ω | ε * r / 2 < |X.score a r u y ω - X.mean r u|} := by
          refine measureReal_mono ?_ (measure_ne_top _ _)
          intro ω hω
          simp only [mem_ofPred_eq] at hω ⊢
          have := abs_sub_le (X.score a r u y ω) (X.mean r u) (r * X.speed u)
          have e : |X.mean r u - r * X.speed u| ≤ ε * r / 2 := by
            rw [abs_sub_comm, abs_of_nonneg h0]; exact h1.trans hm
          linarith
      _ ≤ _ := ht
      _ ≤ 2 * Real.exp (-(c * ε ^ 2 * r)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
          have e1 : ε ^ 2 * r / 4 ≤ min ((ε * r / 2) ^ 2 / r) (ε * r / 2) := by
            refine le_min (le_of_eq (by field_simp; ring)) ?_
            nlinarith [mul_nonneg (mul_nonneg hε.le hr0.le) (sub_nonneg.mpr hε1),
              mul_pos hε hr0]
          have e2 : 0 ≤ 1 / (4 * (1 + stickyGain 1) ^ 2) := by positivity
          have e3 := mul_le_mul_of_nonneg_left e1 e2
          have e4 : 1 / (4 * (1 + stickyGain 1) ^ 2) * (ε ^ 2 * r / 4) = c * ε ^ 2 * r := by
            change 1 / (4 * D ^ 2) * (ε ^ 2 * r / 4) = 1 / (16 * D ^ 2) * ε ^ 2 * r
            field_simp; ring
          rw [neg_mul]; linarith
      _ ≤ 2 * (2 + r) ^ A * Real.exp (-(c * ε ^ 2 * r)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          linarith
  · -- the bound is at least one
    push Not at hs
    refine measureReal_le_one.trans ?_
    have e : 1 ≤ (2 + r) ^ A * Real.exp (-(c * ε ^ 2 * r)) := by
      rw [Real.rpow_def_of_pos (by linarith), ← Real.exp_add]
      apply Real.one_le_exp
      have := mul_le_mul_of_nonneg_left hs.le hc.le
      unfold A
      nlinarith
    linarith

end TetrominoDeposition.Mix.LocalMotion
