/-
Le Chen. Choose the tail exponent after the growth rate of the radius. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.LocalGrid

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : LocalData Ω} {μ : Gaussian.Law} [IsProbabilityMeasure μ] {α : unitInterval}
  {t : ℕ} {s : Time} {y : ℤ} {c ε q p M A B K z m C : ℝ}

lemma radius_decay {T : ℝ} (hc : 0 < c) (he : 0 < ε) (hk : 0 < K) (hM : 0 < M)
    (ht : 0 < T) (hm : c*T^ε ≤ m) :
    T * (m/K)^(-((M+1)/ε)) ≤ (c/K)^(-((M+1)/ε)) * T^(-M) := by
  have h : c/K * T^ε ≤ m/K := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hm hk.le
  refine (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by positivity) h (by exact neg_nonpos.mpr (by positivity)))
      ht.le).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul ht.le,
    show ε * -((M+1)/ε) = -M-1 by field_simp; ring, Real.rpow_sub_one ht.ne']
  field_simp

lemma wide_exit (hA : 1 ≤ A) (hsafe : SafeCost P D μ A)
    (hc : 0 < c) (he : 0 < ε) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℕ in atTop, ∀ s : Time, s ≤ 2*(t:Time) →
      ∀ (y : ℤ) (m : ℝ), c*(t:ℝ)^ε ≤ m → ∀ k : Cut,
      (P.prod μ).real (D.exits k s y (m*D.width t)) ≤ C * (t:ℝ)^(-M) := by
  let K := reachBand A D.v
  have hk : 0 < K := zero_lt_one.trans_le (reachBand_one hA D.v)
  obtain ⟨C,hC,ht⟩ := hsafe ((M+1)/ε) (by positivity)
  refine ⟨7*C*(c/K)^(-((M+1)/ε)),by positivity,?_⟩
  filter_upwards [ht, ((tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (K/c)] with t h hr s hs y m hm k
  have hp := zero_lt_one.trans_le (h.1.1.trans h.1.2.1)
  have hl : K ≤ m :=
    le_trans ((div_le_iff₀ hc).mp hr) (by rw [mul_comm]; exact hm)
  have hz := (one_le_div hk).mpr hl
  refine (grid_cost hA h.1 (by positivity : 0 < C*(m/K)^(-((M+1)/ε)))
    (fun u hu i => h.2 u hu i _ hz) hs hz (mul_div_cancel₀ _ hk.ne').le k).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (radius_decay hc he hk hM hp hm) hC.le]

end TetrominoDeposition.Endgame
