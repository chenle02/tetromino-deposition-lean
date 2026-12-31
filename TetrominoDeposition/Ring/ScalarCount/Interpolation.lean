/-
Le Chen. The moment interpolation in the fixed-count lower bound.
-/
module

public import TetrominoDeposition.Ring.ScalarCount.Target
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Ring.ScalarCount

variable {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- The fourth power removes the root in the real norm. -/
lemma fourth {X : S → ℝ} (h : MemLp X 4 P) :
    (∫ ω, |X ω|^4 ∂P) = (lpNorm X 4 P)^4 := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) h.aestronglyMeasurable]
  have hpos : 0 ≤ ∫ ω, |X ω|^4 ∂P := integral_nonneg fun ω => by positivity
  norm_num [Real.norm_eq_abs, Real.rpow_ofNat]
  simpa using (Real.rpow_inv_natCast_pow (n := 4) hpos (by decide)).symm

/-- Young's inequality in polynomial form, with the scale left free. -/
lemma pointwise (a r x : ℝ) (ha : 0 ≤ a) (hr : 0 ≤ r) :
    3*a^2*r * x^2 ≤ r^3 * |x|^4 + 2*a^3 * |x| := by
  rw [← sq_abs x, ← sub_nonneg]
  have eq : r^3 * |x|^4 + 2*a^3 * |x| - 3*a^2*r * |x|^2 =
      |x| * (r*|x| - a)^2 * (r*|x| + 2*a) := by ring
  rw [eq]
  positivity

lemma interpolate {X : S → ℝ} (hx : MemLp X 2 P) (h : MemLp X 4 P)
    {d k K : ℝ} (hd : 0 < d) (hk : 0 < k) (hK : 0 < K)
    (hv : k*d^2 ≤ ∫ ω, X ω ^ 2 ∂P) (hm : lpNorm X 4 P ≤ K*d) :
    k * Real.sqrt k * d / K^2 ≤ ∫ ω, |X ω| ∂P := by
  let a := K^2*d
  let r := Real.sqrt k
  have ha : 0 < a := by unfold a; positivity
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have i₄ : Integrable (fun ω => |X ω|^4) P := by
    have ht : MemLp X (↑(4:ℕ)) P := by simpa using h
    simpa only [Real.norm_eq_abs] using ht.integrable_norm_pow (by decide)
  have i₁ : Integrable (fun ω => |X ω|) P := (hx.integrable one_le_two).abs
  have hp := integral_mono (hx.integrable_sq.const_mul (3*a^2*r))
    ((i₄.const_mul (r^3)).add (i₁.const_mul (2*a^3))) (fun ω => pointwise a r (X ω) ha.le hr)
  simp only [Pi.add_apply] at hp
  rw [integral_add (i₄.const_mul _) (i₁.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, fourth h] at hp
  have hlow := mul_le_mul_of_nonneg_left hv (show 0 ≤ 3*a^2*r by positivity)
  have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lpNorm_nonneg hm 4)
    (show 0 ≤ r^3 by positivity)
  have hpow : r^3 = k*r := by rw [pow_succ, show r^2 = k from Real.sq_sqrt hk.le]
  have hu' := hlow.trans (hp.trans (add_le_add_left hu _))
  rw [hpow] at hu'
  apply (div_le_iff₀ (by positivity : 0 < K^2)).mpr
  apply le_of_mul_le_mul_left _ (show 0 < 2*K^4*d^3 by positivity)
  unfold a at hu'
  change 2*K^4*d^3 * (k*r*d) ≤ _
  linarith only [hu']

end TetrominoDeposition.Ring.ScalarCount
