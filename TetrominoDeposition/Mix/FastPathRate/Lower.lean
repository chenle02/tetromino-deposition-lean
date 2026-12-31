/-
Le Chen. L:mix-rate, the lower half of (E:mix-24): the exponential moment of
the flat score, with one constant for all fractions, gives a b² below every cost.
-/
module

public import TetrominoDeposition.Mix.FastPathRate.Gains
public import TetrominoDeposition.Mix.ScoreBias

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace TetrominoDeposition.Mix.FastPathRate

open Ages (Diagram)

universe v

theorem rate_lower : ∃ a : ℝ, 0 < a ∧ ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (b : ℝ),
    0 < b → b ≤ 1 → a * b ^ 2 ≤ stickyRate X b := by
  obtain ⟨_, _, H⟩ := uniformScore.{v} 0 le_rfl
  let D := stickyGain 0
  have hD : 0 ≤ D := by unfold D stickyGain; positivity
  let M := 1 + D ^ 2
  have hM : 0 < M := by positivity
  refine ⟨1 / (4 * M), by positivity, ?_⟩
  intro S _ X b hb hb1
  have h := (H S X).2.1 0 (by simp)
  refine le_ciInf fun j => ?_
  let m := j + 1
  have hm : (0 : ℝ) < m := by positivity
  let θ := b / (2 * M)
  have hθ : 0 < θ := by positivity
  have hθ1 : |θ| ≤ 1 / (2 * D) ∨ D = 0 := by
    rcases hD.eq_or_lt with h0 | h0
    · exact .inr h0.symm
    · left
      rw [abs_of_pos hθ, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (D - 1)]
  have hDp : 0 < D := by unfold D stickyGain; positivity
  have hθ2 : |θ| ≤ 1 / (2 * D) := hθ1.resolve_right hDp.ne'
  obtain ⟨hi, hy⟩ := h.2.1 m θ hm.le hθ2 0
  have mean := h.2.2.2.1 m hm.le
  -- Chernoff
  have tail : gainChance X b m ≤ Real.exp (-(1 / (4 * M) * b ^ 2 * m)) := by
    have h1 := mul_meas_ge_le_integral_of_nonneg (μ := X.law)
      (Eventually.of_forall fun ω => (Real.exp_pos
        (θ * (X.score 0 m 0 0 ω - X.mean m 0))).le) hi (Real.exp (θ * (b * m)))
    have h2 : gainChance X b m ≤ X.law.real {ω | Real.exp (θ * (b * m)) ≤
        Real.exp (θ * (X.score 0 m 0 0 ω - X.mean m 0))} := by
      refine measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)
      have hω' : (X.speed 0 + b) * (m : ℝ) ≤ X.score 0 m 0 0 ω := hω
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hθ.le)
      linarith
    have h3 : Real.exp (θ * (b * m)) * gainChance X b m ≤ Real.exp (M * θ ^ 2 * m) :=
      (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans (h1.trans hy)
    have h4 : M * θ ^ 2 * m = θ * (b * m) + -(1 / (4 * M) * b ^ 2 * m) := by
      simp only [θ]; field_simp; ring
    rw [h4, Real.exp_add] at h3
    exact le_of_mul_le_mul_left h3 (Real.exp_pos _)
  have pos := (gains X).pos b m (Nat.succ_le_succ (Nat.zero_le j))
  have hl := Real.log_le_log pos tail
  rw [Real.log_exp] at hl
  change _ ≤ -Real.log (gainChance X b m) / m
  rw [le_div_iff₀ hm]
  linarith

end TetrominoDeposition.Mix.FastPathRate
