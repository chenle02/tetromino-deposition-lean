/-
Le Chen. Polynomial moments from an exponential tail above one unit. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.TailMomentSlices
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Function

namespace TetrominoDeposition.Ages.Diagram

def tailFactor (c C : ℝ) (k : ℕ) : ℝ :=
  max C (Real.exp c) * ∑' n : ℕ, (n:ℝ)^k * Real.exp (-(c/2)*n)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {f : Ω → ℝ} {B c C : ℝ}

lemma tailSlice_integrable (hf : AEMeasurable f P) (hn : ∀ᵐ ω ∂P, 0 ≤ f ω)
    (hB : 0 < B) (k n : ℕ) : IntegrableOn (fun ω => f ω ^ k) (tailSlice f B n) P :=
  Measure.integrableOn_of_bounded (measure_ne_top _ _) (hf.pow_const k).aestronglyMeasurable
    (tailSlice_norm hf hn hB k n)

lemma tailSlice_integral (hf : AEMeasurable f P) (hn : ∀ᵐ ω ∂P, 0 ≤ f ω)
    (hc : 0 < c) (hB : 0 < B)
    (ht : ∀ z : ℝ, 1 ≤ z → P.real {ω | z*B < f ω} ≤ C * Real.exp (-c*z)) (k n : ℕ) :
    (∫ ω in tailSlice f B n, ‖f ω ^ k‖ ∂P) ≤
      (max C (Real.exp c) * B^k) * ((n:ℝ)^k * Real.exp (-(c/2)*n)) := by
  have hi := (tailSlice_integrable hf hn hB k n).integrable.norm
  have he := integral_mono_ae hi (integrable_const (((n:ℝ)*B)^k)) (tailSlice_norm hf hn hB k n)
  rw [setIntegral_const, smul_eq_mul] at he
  refine he.trans ((mul_le_mul_of_nonneg_right (tailSlice_mass hc hB ht n)
    (pow_nonneg (mul_nonneg (Nat.cast_nonneg n) hB.le) k)).trans_eq ?_)
  rw [mul_pow]
  ring

/-- Integrate each slice before summing. No integrability is assumed. -/
lemma tail_power (hf : AEMeasurable f P) (hn : ∀ᵐ ω ∂P, 0 ≤ f ω)
    (hc : 0 < c) (hB : 0 < B)
    (ht : ∀ z : ℝ, 1 ≤ z → P.real {ω | z*B < f ω} ≤ C * Real.exp (-c*z)) (k : ℕ) :
    Integrable (fun ω => f ω ^ k) P ∧ (∫ ω, f ω ^ k ∂P) ≤ tailFactor c C k * B^k := by
  have hs : HasSum (fun n : ℕ => (max C (Real.exp c) * B^k) *
      ((n:ℝ)^k * Real.exp (-(c/2)*n))) (tailFactor c C k * B^k) := by
    unfold tailFactor
    rw [mul_right_comm (max C (Real.exp c)) _ (B^k)]
    exact (Real.summable_pow_mul_exp_neg_nat_mul k (half_pos hc)).hasSum.mul_left _
  have hb := tailSlice_integral hf hn hc hB ht k
  have hs' : Summable (fun n => ∫ ω in tailSlice f B n, ‖f ω ^ k‖ ∂P) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hb hs.summable
  have hi := integrableOn_iUnion_of_summable_integral_norm
    (tailSlice_integrable hf hn hB k) hs'
  have hu : HasSum (fun n => ∫ ω in tailSlice f B n, ‖f ω ^ k‖ ∂P)
      (∫ ω in ⋃ n, tailSlice f B n, ‖f ω ^ k‖ ∂P) :=
    hasSum_integral_iUnion_ae (tailSlice_meas hf B)
      ((tailSlice_disjoint f B).mono fun _ _ h => h.aedisjoint) hi.integrable.norm
  rw [tailSlice_univ, integrableOn_univ] at hi
  rw [tailSlice_univ, Measure.restrict_univ] at hu
  refine ⟨hi, (integral_mono hi hi.norm ?_).trans (hasSum_le hb hu hs)⟩
  exact fun ω => le_abs_self (f ω ^ k)

end TetrominoDeposition.Ages.Diagram
