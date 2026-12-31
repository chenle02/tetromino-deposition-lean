/-
Le Chen. A polynomial tail at all positive levels in absolute height units. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.LocalLoss

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : LocalData Ω} {μ : Gaussian.Law} [IsProbabilityMeasure μ] {α : unitInterval}
  {t : ℕ} {s : Time} {y : ℤ} {c ε q p M A B K z m C : ℝ}

lemma crude_loss (hA : 1 ≤ A) (hsafe : SafeCost P D μ A) (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℕ in atTop, ∀ s : Time, s ≤ 2*(t:Time) →
      ∀ (y : ℤ) (r : ℝ), 0 ≤ r → ∀ (k : Cut) (u : ℝ), 0 < u →
      (P.prod μ).real {w | u < |D.loss k s y r w|} ≤ C * (t:ℝ)^p * u^(-p) := by
  let K := lossBand A D.v
  have hk : 0 < K := lossBand_pos _ _
  obtain ⟨C,hC,ht⟩ := hsafe p hp
  refine ⟨(C+1)*K^p,by positivity,?_⟩
  filter_upwards [ht] with t h s hs y r hr k u hu
  have ht' := zero_lt_one.trans_le (h.1.1.trans h.1.2.1)
  rw [mul_assoc (C+1), ← Real.mul_rpow hk.le ht'.le, mul_assoc,← div_power hu (by positivity)]
  by_cases hz : 1 ≤ u / (K*t)
  · refine (le_trans (measureReal_mono ?_) (h.2 s hs y _ hz)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    intro w he hw
    have hl := loss_bound hA h.1 hs hz hw hr k
    exact (not_lt_of_ge (hl.trans_eq (mul_div_cancel₀ _ (by positivity : K*t ≠ 0)))) he
  · refine (real_one _ _).trans (one_le_mul_of_one_le_of_one_le (by linarith) ?_)
    rw [Real.rpow_neg (by positivity)]
    exact (one_le_inv₀ (by positivity)).mpr
      (Real.rpow_le_one (by positivity) (le_of_not_ge hz) hp.le)

lemma combine_prices {x u H T : ℝ} (ht : 0 < T) (hu : 0 < u)
    (hc : 0 < C) (hh : 0 < H) (hx : 0 ≤ x)
    (he : x ≤ H * T^(-((M+1)*(2*p))))
    (hl : x ≤ C * T^(2*p) * (T^(-M)*u)^(-(2*p))) :
    x ≤ (H+C)*u^(-p) := by
  have cost := mul_le_mul he hl hx (by positivity)
  have eq : H * T^(-((M+1)*(2*p))) * (C * T^(2*p) * (T^(-M)*u)^(-(2*p))) =
      H*C*(u^(-p))^2 := by
    rw [Real.mul_rpow (by positivity) hu.le,← Real.rpow_mul ht.le,
      show -(2*p) = -p * 2 by ring, Real.rpow_mul hu.le, Real.rpow_two]
    have one : T^(-((M+1)*(2*p))) * T^(2*p) * T^(-M * (-(2*p))) = 1 := by
      rw [← Real.rpow_add ht,← Real.rpow_add ht,
        show -((M+1)*(2*p))+2*p + -M * (-(2*p)) = 0 by ring,Real.rpow_zero]
    refine Eq.trans ?_ ((congrArg (fun x => H*C*(u^(-p))^2*x) one).trans (mul_one _))
    ring_nf
  rw [eq] at cost
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [cost,mul_nonneg
    (show 0 ≤ (H+C)^2-H*C by nlinarith [sq_nonneg (H-C)]) (sq_nonneg (u^(-p)))]

end TetrominoDeposition.Endgame
