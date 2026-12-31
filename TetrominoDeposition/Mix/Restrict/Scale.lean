/-
Le Chen. The scale at the age 2n is between A and 2A. The speed is
convex, so half the slope gives at most half the gain. Book, Chapter 19, proof of L:mix-local,
"at horizon 2n use E:mix-10".
-/
module

public import TetrominoDeposition.Mix.RestrictTarget
public import TetrominoDeposition.Mix.ScoreSticky

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.Restrict

open Ages (Diagram)

universe v

variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

lemma speed_continuous : Continuous X.speed := by
  have h := (sticky_speed X).2.1
  exact (LipschitzWith.of_dist_le_mul (K := 1) fun u w => by
    simpa [Real.dist_eq] using h u w).continuous

variable {X}

/-- A² ≤ n, since the speed is 1-Lipschitz. -/
lemma scale_square {n A : ℝ} (hn : 0 ≤ n) (h : IsScale X n A) : A ^ 2 ≤ n := by
  have hA : 0 < A := one_pos.trans_le h.1
  have h₁ : X.speed (1/A) - X.speed 0 ≤ 1/A := by
    refine (le_abs_self _).trans (((sticky_speed X).2.1 (1/A) 0).trans ?_)
    rw [sub_zero, abs_of_pos (one_div_pos.2 hA)]
  have h₂ : A ≤ n * (1/A) := h.2.symm.le.trans (mul_le_mul_of_nonneg_left h₁ hn)
  rw [mul_one_div, le_div_iff₀ hA] at h₂
  nlinarith

/-- The scale at twice the age. -/
theorem scale_double {n A : ℝ} (hn : 1 ≤ n) (h : IsScale X n A) :
    ∃ K : ℝ, IsScale X (2*n) K ∧ A ≤ K ∧ K ≤ 2*A := by
  have hA : 0 < A := one_pos.trans_le h.1
  have hc := (sticky_speed X).1
  let f : ℝ → ℝ := fun K => K - 2*n*(X.speed (1/K) - X.speed 0)
  have hf : ContinuousOn f (Icc A (2*A)) := by
    refine continuousOn_id.sub (continuousOn_const.mul
      (((speed_continuous X).comp_continuousOn ?_).sub continuousOn_const))
    exact continuousOn_const.div continuousOn_id fun x hx => (hA.trans_le hx.1).ne'
  have h1 : f A ≤ 0 := by
    have := h.2
    change A - 2*n*(X.speed (1/A) - X.speed 0) ≤ 0
    nlinarith
  have h2 : 0 ≤ f (2*A) := by
    have h3 := hc.2 (mem_univ (1/A)) (mem_univ (0:ℝ)) (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    simp only [smul_eq_mul, mul_zero, add_zero] at h3
    rw [show 1/2*(1/A) = 1/(2*A) by field_simp] at h3
    have := h.2
    change 0 ≤ 2*A - 2*n*(X.speed (1/(2*A)) - X.speed 0)
    nlinarith
  obtain ⟨K,hK,he⟩ := intermediate_value_Icc (by linarith) hf ⟨h1,h2⟩
  have he' : K - 2*n*(X.speed (1/K) - X.speed 0) = 0 := he
  exact ⟨K,⟨h.1.trans hK.1,by linarith⟩,hK.1,hK.2⟩

end TetrominoDeposition.Mix.Restrict
