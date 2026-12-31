/-
Le Chen. D. A geometric summation for spatial tests. Adapt Cell/PowerSegmentNumbers
and PowerSegmentClosure to every ratio A ≥ 2.
-/
module

public import TetrominoDeposition.Sh.Tests.LocalWord
public import TetrominoDeposition.Cell.PowerSegmentNumbers

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.AnchorTest

open Graphical
open Cell (Window initialWindow moveWindow)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

lemma series_at (C A : ℝ) (hA : 2 ≤ A) (hC : 1 ≤ C) : ∃ K : ℝ, 0 < K ∧ ∃ M : ℕ, ∀ y r : ℝ, 0 < y → 1 ≤ r →
    ∀ j : ℕ, C * (1 + A^j * r)^C *
        Real.exp (-(y * (r + (A^j * r)^(1 - (1/2 : ℝ))))) ≤
      K / y^M * Real.exp (-(y * r)) * (1/2)^j := by
  let n := ⌈C⌉₊
  let M := 2 * (n + 1)
  refine ⟨C * 2^n * M.factorial, by positivity, M, fun y r hy hr j => ?_⟩
  have hp : (1:ℝ) ≤ (2:ℝ)^j := one_le_pow₀ one_le_two
  set w := A^j * r with hw
  have hpw : (2:ℝ)^j ≤ w := by
    calc
      _ ≤ (2:ℝ)^j*r := le_mul_of_one_le_right (by positivity) hr
      _ ≤ A^j*r := by gcongr
  have w1 : 1 ≤ w := by linarith
  have w0 : 0 < w := by linarith
  set sq := w^(1 - (1/2 : ℝ)) with hsq
  have sq0 : 0 < sq := Real.rpow_pos_of_pos w0 _
  have sqsq : sq * sq = w := by
    rw [hsq, ← Real.rpow_add w0]; norm_num
  have e₁ : (1 + w)^C ≤ (2 * w)^n := by
    calc (1 + w)^C ≤ (2 * w)^C := Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
      _ ≤ (2 * w)^(n:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil C)
      _ = (2 * w)^n := Real.rpow_natCast _ _
  have e₂ : Real.exp (-(y * (r + sq))) = Real.exp (-(y * r)) * Real.exp (-(y * sq)) := by
    rw [← Real.exp_add]; congr 1; ring
  have e₃ : Real.exp (-(y * sq)) ≤ M.factorial / (y^M * w^(n+1)) := by
    have := Cell.Traced.exp_neg_le_pow (mul_pos hy sq0) M
    have e : (y * sq)^M = y^M * w^(n+1) := by
      rw [mul_pow]; congr 1
      simp only [M]
      rw [pow_mul, pow_two, sqsq]
    rwa [e] at this
  have hE : 0 < Real.exp (-(y * r)) := Real.exp_pos _
  have e₄ : 1 / w ≤ (1/2 : ℝ)^j := by
    rw [one_div_pow, one_div, one_div]
    exact inv_anti₀ (by positivity) hpw
  rw [e₂]
  calc C * (1 + w)^C * (Real.exp (-(y * r)) * Real.exp (-(y * sq)))
      ≤ C * (2 * w)^n * (Real.exp (-(y * r)) * (M.factorial / (y^M * w^(n+1)))) := by gcongr
    _ = C * 2^n * M.factorial / y^M * Real.exp (-(y * r)) * (1 / w) := by
        rw [mul_pow, pow_succ]; field_simp
    _ ≤ C * 2^n * M.factorial / y^M * Real.exp (-(y * r)) * (1/2)^j := by gcongr

lemma union_geometric (E : Set Ω) (F : ℕ → Set Ω)
    (h : ∀ᵐ ω ∂P, ω ∈ E → ∃ j, ω ∈ F j) {g : ℝ} (hg : 0 ≤ g)
    (hterm : ∀ j : ℕ, P.real (F j) ≤ g * (1/2)^j) : P.real E ≤ 2*g := by
  have hsum : Summable fun j : ℕ => g * ((1:ℝ)/2)^j := summable_geometric_two.mul_left g
  have hsub : E ≤ᵐ[P] ⋃ j, F j := h.mono fun _ hh hω => mem_iUnion.2 (hh hω)
  have hm : P E ≤ ENNReal.ofReal (2*g) := by
    calc
      P E ≤ P (⋃ j, F j) := measure_mono_ae hsub
      _ ≤ ∑' j, P (F j) := measure_iUnion_le _
      _ ≤ ∑' j : ℕ, ENNReal.ofReal (g * ((1:ℝ)/2)^j) := by
        refine tsum_le_tsum fun j => ?_
        rw [← ofReal_measureReal (measure_ne_top _ _)]
        exact ENNReal.ofReal_le_ofReal (hterm j)
      _ = ENNReal.ofReal (∑' j : ℕ, g * ((1:ℝ)/2)^j) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsum).symm
      _ = ENNReal.ofReal (2*g) := by rw [tsum_mul_left, tsum_geometric_two, mul_comm]
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
  rwa [ENNReal.toReal_ofReal (by positivity)] at he

/-- At ω = 1/2 the full exponent controls both the initial scale
and the square root of the current scale. -/
lemma half_scale {A r : ℝ} (hA : 2 ≤ A) (hr : 1 ≤ r) (j : ℕ) :
    r + (A^j*r)^(1-(1/2:ℝ)) ≤ 2 * (r*A^j*A^(-((j:ℝ)*(1/2)))) := by
  have hA0 : 0 < A := by linarith
  have he : A^j * A^(-((j:ℝ)*(1/2))) = (A^j)^(1-(1/2:ℝ)) := by
    rw [← Real.rpow_natCast,← Real.rpow_add hA0,← Real.rpow_mul hA0.le]
    congr 1; ring
  rw [mul_assoc r,he,Real.mul_rpow (by positivity) (by positivity)]
  have h1 : 1 ≤ (A^j)^(1-(1/2:ℝ)) :=
    Real.one_le_rpow (one_le_pow₀ (by linarith)) (by norm_num)
  have h2 : r^(1-(1/2:ℝ)) ≤ r := Real.rpow_le_self_of_one_le hr (by norm_num)
  linarith only [le_mul_of_one_le_right (show 0 ≤ r by linarith) h1,
    mul_le_mul_of_nonneg_left h2 (zero_le_one.trans h1)]

end TetrominoDeposition.Sh.AnchorTest
