/-
Le Chen. One fourth-moment step with a vanishing cubic mixed moment. Book, Chapter 17. Shared
by 5B and 5C.
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Ring.ColourMoment

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S Y : Ω → ℝ}

lemma four_four_two : ENNReal.HolderTriple 4 4 2 := by
  refine ⟨?_⟩
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

lemma fourth (hS : MemLp S 4 P) :
    (∫ ω, S ω ^ 4 ∂P) = lpNorm S 4 P ^ 4 := by
  have he : Even (4:ℕ) := ⟨2, rfl⟩
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    hS.aestronglyMeasurable, ENNReal.toReal_ofNat]
  have h : (4:ℝ) = ((4:ℕ) : ℝ) := by norm_num
  rw [h, Real.rpow_inv_natCast_pow
    (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) (by decide)]
  simp only [Real.rpow_natCast, Real.norm_eq_abs, he.pow_abs]

lemma integrable_fourth (hS : MemLp S 4 P) : Integrable (fun ω => S ω ^ 4) P := by
  have he : Even (4:ℕ) := ⟨2, rfl⟩
  have hm : MemLp S ((4:ℕ) : ENNReal) P := by simpa
  simpa only [Real.norm_eq_abs, he.pow_abs] using hm.integrable_norm_pow (by decide)

/-- Cauchy–Schwarz on the squares. -/
lemma mixed (hS : MemLp S 4 P) (hY : MemLp Y 4 P) :
    (∫ ω, S ω ^ 2 * Y ω ^ 2 ∂P) ≤ lpNorm S 4 P ^ 2 * lpNorm Y 4 P ^ 2 := by
  let _ := four_four_two
  have hs : MemLp (fun ω => S ω ^ 2) (ENNReal.ofReal 2) P := by
    rw [ENNReal.ofReal_ofNat]
    simpa only [sq, Pi.mul_def] using (hS.mul hS : MemLp (S*S) 2 P)
  have hy : MemLp (fun ω => Y ω ^ 2) (ENNReal.ofReal 2) P := by
    rw [ENNReal.ofReal_ofNat]
    simpa only [sq, Pi.mul_def] using (hY.mul hY : MemLp (Y*Y) 2 P)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall fun _ =>
      sq_nonneg _) hs hy
  simp only [Real.rpow_two, ← pow_mul, show 2 * 2 = (4:ℕ) from rfl, fourth hS, fourth hY,
    ← Real.sqrt_eq_rpow] at h
  simpa only [show (4:ℕ) = 2 * 2 from rfl, pow_mul, Real.sqrt_sq (sq_nonneg _)] using h

lemma pointwise (s y : ℝ) :
    (s+y)^4 ≤ s^4 + 4*(s^3*y) + 8*(s^2*y^2) + 3*y^4 := by
  linarith only [sq_nonneg (s*y-y^2)]

/-- Use the real-valued fourth norms. No independence or centring is
needed once the mixed moment vanishes. -/
lemma scalar (hS : MemLp S 4 P) (hY : MemLp Y 4 P)
    (hz : (∫ ω, (S ω)^3 * Y ω ∂P) = 0) :
    lpNorm (S+Y) 4 P ^ 2 ≤ lpNorm S 4 P ^ 2 + 4 * lpNorm Y 4 P ^ 2 := by
  let _ := four_four_two
  have hs : MemLp (S*S) 2 P := hS.mul hS
  have hy : MemLp (Y*Y) 2 P := hY.mul hY
  have hxy : MemLp (S*Y) 2 P := hS.mul hY
  have h31 : Integrable (fun ω => S ω ^ 3 * Y ω) P := by
    simpa only [Pi.mul_def, pow_succ, pow_zero, one_mul, mul_assoc] using
      hs.integrable_mul hxy
  have h22 : Integrable (fun ω => S ω ^ 2 * Y ω ^ 2) P := by
    simpa only [Pi.mul_def, sq] using hs.integrable_mul hy
  have i₁ := integrable_fourth hS
  have i₂ := h31.const_mul 4
  have i₃ := h22.const_mul 8
  have i₄ := (integrable_fourth hY).const_mul 3
  have hh := integral_mono (integrable_fourth (hS.add hY))
    (((i₁.add i₂).add i₃).add i₄) (fun ω => pointwise (S ω) (Y ω))
  rw [fourth (hS.add hY), integral_add' ((i₁.add i₂).add i₃) i₄,
    integral_add' (i₁.add i₂) i₃, integral_add' i₁ i₂, integral_const_mul,
    integral_const_mul, integral_const_mul, hz, fourth hS, fourth hY] at hh
  apply (pow_le_pow_iff_left₀ (sq_nonneg _) (by positivity) (by decide : (2:ℕ) ≠ 0)).mp
  linarith only [hh, mixed hS hY, show 0 ≤ lpNorm Y 4 P ^ 4 from by positivity]

end TetrominoDeposition.Ring.ColourMoment
