/-
Le Chen. The normalized comparison inside L:tt-double. Book, Chapter 16.
To double the time by joining two intervals of equal length, we follow the draft KPZ scaling for
ballistic deposition directed by James Stephens. Compare Section 7 of A conditional mean test for
the directed landscape, a manuscript of the FPP-fluctuations project.
-/
module

public import TetrominoDeposition.Endgame.DoubleMomentsCovariance

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace TetrominoDeposition.Endgame

open Three

/-- Conditional on the two moment families and the uniform offer comparison.
The stronger restriction on e ensures decay. The estimates also hold before
imposing that restriction. -/
theorem doubleMoments : DoubleMoments := by
  intro P Q _ _ ε e he _ hp hq ho
  obtain ⟨A,ha,ho⟩ := ho
  obtain ⟨C,hc,h⟩ := matched_eventually he hp hq ha ho
  obtain ⟨a,ha',h₁⟩ := small_eventually he hp
  obtain ⟨b,hb',h₂⟩ := small_eventually he hq
  let B := max a b
  have hb : 0 < B := ha'.trans_le (le_max_left _ _)
  refine ⟨4*C + 8*B*C, by positivity, ?_⟩
  filter_upwards [h,h₁,h₂,eventually_ge_atTop 1] with t ht hp' hq' ht1
  have ht' : 1 ≤ (t : ℝ) := by exact_mod_cast ht1
  have ht0 : 0 < (t : ℝ) := by linarith
  constructor
  · intro k hk i
    have hi := ht (List.ofFn i) (by simpa using hk)
    rw [poly_ofFn] at hi
    refine ⟨hi.1, hi.2.1, hi.2.2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
    linarith [show 0 < 8*B*C by positivity]
  · have lift {R : Measure Point} {d : ℝ} (hd : d ≤ B) (hr : Small R (d*(t : ℝ)^ε)) :
        Small R (B*(t : ℝ)^ε) := by
      have hle := mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ (t : ℝ)^ε)
      exact fun i => ⟨(hr i).1, (hr i).2.1.trans hle, (hr i).2.2.1, (hr i).2.2.2.trans hle⟩
    refine (cov_bound (lift (le_max_left a b) hp') (lift (le_max_right a b) hq')
      (by positivity) ht).trans ?_
    have hw : (t : ℝ)^(5*ε-e) = (t : ℝ)^ε * (t : ℝ)^(4*ε-e) := by
      rw [← Real.rpow_add ht0, show ε+(4*ε-e) = 5*ε-e by ring]
    have hm := Real.rpow_le_rpow_of_exponent_le ht' (show 4*ε-e ≤ 5*ε-e by linarith)
    rw [hw] at hm ⊢
    linarith [mul_le_mul_of_nonneg_left hm hc.le]

end TetrominoDeposition.Endgame
