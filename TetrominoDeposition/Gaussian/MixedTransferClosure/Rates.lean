/-
Le Chen. Rates after the fourth-moment cutoff. G03, Chapter 16.
-/
module

public import TetrominoDeposition.Gaussian.MixedTransferClosure.Coupling

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Gaussian.Transfer

open Graphical Cell

/-- Set x = m^δ and q = √m x. The first term uses two of the three
available powers of x in the scale lower bound. -/
lemma cutoff_cost {m x c b A K L : ℝ} (hm : 0 < m) (hx : 1 ≤ x)
    (hc : 0 < c) (hA : 0 < A) (hK : 0 < K) (hL : 0 < L)
    (hb : c * Real.sqrt m * x^2 ≤ b) :
    Real.sqrt m * x * (m * (A/b + A/b)) +
      4 / (Real.sqrt m * x)^2 * (K*m^2 + L*m^2) ≤
        (2*A/c + 4*(K+L)) * (m/x) := by
  have hx' : 0 < x := zero_lt_one.trans_le hx
  have hs := Real.sqrt_pos_of_pos hm
  have h : A/b ≤ A/(c * Real.sqrt m * x^2) :=
    div_le_div_of_nonneg_left hA.le (by positivity) hb
  rw [add_mul (2*A/c)]
  apply add_le_add
  · refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (add_le_add h h) hm.le) (mul_nonneg hs.le hx'.le)).trans_eq ?_
    field_simp
    ring
  · calc
      _ = 4*(K+L) * (m/x) / x := by
        rw [mul_pow, Real.sq_sqrt hm.le]
        field_simp
      _ ≤ _ := div_le_self (by positivity) hx

variable {Ω : Type*} [MeasurableSpace Ω] {σ : Law} [IsProbabilityMeasure σ]
  {X : Ages.Diagram Ω}

/-- One constant pays for both the normalized estimate at the finite
horizon and the error of changing both factors to the stationary law. -/
lemma large_cost {m : ℕ} {r : Time} {A K L c C b β ε δ : ℝ}
    (hm : 1 ≤ m) (hA : 0 < A) (hK : 0 < K) (hL : 0 < L)
    (hc : 0 < c) (hC : 0 < C) (hd : 0 < δ) (hβ : δ ≤ β) (hε : δ ≤ ε/3)
    (hb : c * Real.sqrt m * (m : ℝ)^ε ≤ b)
    (h : Coupled σ X r (A/b)) (hs : Fourth σ id m K)
    (hf : Fourth X.law (flat X r) m L) (a : Test m)
    (hflat : |∫ ω, a.prod (flat X r ω) ∂X.law| ≤ C * (m : ℝ) ^ (1-β)) :
    |∫ Y, a.prod Y ∂σ| ≤ (2*A/c + 4*(K+L) + C) * (m : ℝ) ^ (1-δ) := by
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 := zero_lt_one.trans_le hm'
  have hx : 1 ≤ (m : ℝ)^δ := Real.one_le_rpow hm' hd.le
  have hx' : ((m : ℝ)^δ)^2 ≤ (m : ℝ)^ε := by
    rw [sq, ← Real.rpow_add hm0]
    exact Real.rpow_le_rpow_of_exponent_le hm' (by linarith only [hd,hε])
  have hscale := (mul_le_mul_of_nonneg_left hx'
      (show 0 ≤ c * Real.sqrt m by positivity)).trans hb
  have he := (h.expectations hs hf (show 0 < Real.sqrt m * (m : ℝ)^δ by positivity) a).trans
    (cutoff_cost hm0 hx hc hA hK hL hscale)
  have hflat' := hflat.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hm' (show 1-β ≤ 1-δ by linarith only [hβ])) hC.le)
  rw [add_mul, Real.rpow_sub hm0, Real.rpow_one]
  rw [Real.rpow_sub hm0, Real.rpow_one] at hflat'
  exact (sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _ _)).trans (add_le_add he hflat')

end TetrominoDeposition.Gaussian.Transfer
