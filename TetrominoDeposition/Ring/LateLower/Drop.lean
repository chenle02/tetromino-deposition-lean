/-
Le Chen. A comparison independent of a block gives a mean drop. Book L:rc-late, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.LateLower.Target
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Late

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Q : Ω → ℝ} {C A : ℝ}

private lemma mean_gap (ix : Integrable X P) (iq : Integrable Q P)
    (hg : MemLp (X-Q) 4 P) (hb : lpNorm (X-Q) 4 P ≤ 2*(C*A)) :
    (∫ ω, Q ω ∂P) ≤ (∫ ω, X ω ∂P) + 2*(C*A) := by
  have h : ‖∫ ω, (X-Q) ω ∂P‖ ≤ 2*(C*A) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← lpNorm_one_eq_integral_norm hg.aestronglyMeasurable]
    exact le_trans (ENNReal.toReal_mono hg.eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))) hb
  rw [integral_sub' ix iq,Real.norm_eq_abs] at h
  linarith only [(abs_le.mp h).1]

/-- The outside comparison Q is independent of the word W. Restrict to
a low event on W and use the unconditional fourth-norm gap once. -/
lemma on_low {ι : Type*} [MeasurableSpace ι] {W : Ω → ι} {D : Set ι}
    (hA : 0 < A) (mw : Measurable W) (md : MeasurableSet D)
    (hind : IndepFun W Q P) (ix : Integrable X P) (iq : Integrable Q P)
    (hg : MemLp (X-Q) 4 P) (hb : lpNorm (X-Q) 4 P ≤ 2*(C*A))
    (hd : ∀ᵐ ω ∂P, W ω ∈ D → X ω ≤ Q ω - (2*C+2)*A) :
    (∫ ω in W ⁻¹' D, X ω ∂P) ≤ P.real (W ⁻¹' D) * ((∫ ω, X ω ∂P) - A) := by
  have h : Indep (MeasurableSpace.comap W inferInstance)
      (MeasurableSpace.comap Q inferInstance) P := hind
  have hq : (∫ ω in W ⁻¹' D, Q ω ∂P) = P.real (W ⁻¹' D) * ∫ ω, Q ω ∂P :=
    h.setIntegral_eq_mul (f := id) mw.comap_le iq.aemeasurable
      ((comap_measurable W) md) measurable_id.aestronglyMeasurable
  refine (setIntegral_mono_on_ae ix.integrableOn
    (iq.sub (integrable_const ((2*C+2)*A))).integrableOn (mw md) hd).trans ?_
  rw [integral_sub' iq.integrableOn (integrable_const _).integrableOn,
    hq,setIntegral_const,smul_eq_mul,← mul_sub]
  exact mul_le_mul_of_nonneg_left (by linarith only [mean_gap ix iq hg hb,hA])
    measureReal_nonneg

end TetrominoDeposition.Ring.Late
