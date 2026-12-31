/-
Le Chen. Exponential moments of a normalized displacement or shortfall. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.TailMomentPower
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Ages.Diagram

def choiceExpConstant (k K : ℝ) (p : ℕ) : ℝ :=
  max 1 (max K (Real.exp k) * ∑' n : ℕ, (n:ℝ)^p * Real.exp (-(k/4)*n))

lemma choiceExpConstant_pos (k K : ℝ) (p : ℕ) : 0 < choiceExpConstant k K p :=
  zero_lt_one.trans_le (le_max_left _ _)

/-- Integrate on unit slices. Half the decay in the slice mass remains
after paying for the exponential weight. -/
lemma choice_exp_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} {k K t : ℝ}
    (hf : AEMeasurable f P) (hn : ∀ᵐ ω ∂P, 0 ≤ f ω)
    (hk : 0 < k) (ht : 0 ≤ t) (hu : t ≤ k/4)
    (hb : ∀ z : ℝ, 1 ≤ z → P.real {ω | z < f ω} ≤ K * Real.exp (-k*z)) (p : ℕ) :
    Integrable (fun ω => f ω ^ p * Real.exp (t*f ω)) P ∧
    (∫ ω, f ω ^ p * Real.exp (t*f ω) ∂P) ≤ choiceExpConstant k K p := by
  let g (ω : Ω) := f ω ^ p * Real.exp (t*f ω)
  let a (n : ℕ) := (n:ℝ)^p * Real.exp (k/4*n)
  have hg : AEMeasurable g P := (hf.pow_const p).mul (hf.const_mul t).exp
  have ha (n : ℕ) : ∀ᵐ ω ∂P.restrict (tailSlice f 1 n), ‖g ω‖ ≤ a n := by
    filter_upwards [ae_restrict_mem₀ (tailSlice_meas hf 1 n), ae_restrict_of_ae hn] with ω hm hp
    change ⌈f ω / 1⌉₊ = n at hm
    rw [div_one] at hm
    have hle : f ω ≤ (n:ℝ) := Nat.ceil_le.mp hm.le
    unfold g a
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hp p) (Real.exp_pos _).le)]
    exact mul_le_mul (pow_le_pow_left₀ hp hle p)
      (Real.exp_le_exp.mpr (mul_le_mul hu hle hp (ht.trans hu)))
      (Real.exp_pos _).le (by positivity)
  have hi (n : ℕ) : IntegrableOn g (tailSlice f 1 n) P :=
    Measure.integrableOn_of_bounded (measure_ne_top _ _) hg.aestronglyMeasurable (ha n)
  have hb' (z : ℝ) (hz : 1 ≤ z) :
      P.real {ω | z*1 < f ω} ≤ K * Real.exp (-k*z) := by
    simpa only [mul_one] using hb z hz
  have hs := (Real.summable_pow_mul_exp_neg_nat_mul p
    (show 0 < k/4 by positivity)).hasSum.mul_left (max K (Real.exp k))
  have hle (n : ℕ) : (∫ ω in tailSlice f 1 n, ‖g ω‖ ∂P) ≤
      max K (Real.exp k) * ((n:ℝ)^p * Real.exp (-(k/4)*n)) := by
    have he := integral_mono_ae (hi n).integrable.norm (integrable_const (a n)) (ha n)
    rw [setIntegral_const,smul_eq_mul] at he
    have h₀ : 0 ≤ a n := by unfold a; positivity
    refine he.trans ((mul_le_mul_of_nonneg_right (tailSlice_mass hk zero_lt_one hb' n)
      h₀).trans_eq ?_)
    unfold a
    rw [mul_assoc,mul_left_comm (Real.exp _),← Real.exp_add]
    congr 3
    ring
  have hs' : Summable (fun n => ∫ ω in tailSlice f 1 n, ‖g ω‖ ∂P) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hle hs.summable
  have hi' := integrableOn_iUnion_of_summable_integral_norm hi hs'
  have hu' := hasSum_integral_iUnion_ae (tailSlice_meas hf 1)
    ((tailSlice_disjoint f 1).mono fun _ _ h => h.aedisjoint) hi'.integrable.norm
  rw [tailSlice_univ, integrableOn_univ] at hi'
  rw [tailSlice_univ, Measure.restrict_univ] at hu'
  exact ⟨hi', (integral_mono hi' hi'.norm (fun ω => le_abs_self (g ω))).trans
    ((hasSum_le hle hu' hs).trans (le_max_right _ _))⟩

end TetrominoDeposition.Ages.Diagram
