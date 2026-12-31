/-
Le Chen. The exponential inequality for one prescribed list of bins. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.BinWeight
public import Mathlib.Probability.Moments.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Shells.Diameter

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma bin_chernoff {τ C K : ℝ} (hτ : 0 < τ) {m : ℕ} (d : Fin m → ℤ)
    {X : Fin m → Ω → ℝ} (hi : iIndepFun X μ)
    (hm : ∀ j, Integrable (fun ω => Real.exp (τ*X j ω)) μ ∧
      (∫ ω, Real.exp (τ*X j ω) ∂μ) ≤ C) :
    μ.real {ω | K*m + (1/8)*∑ j, |(d j:ℝ)| < ∑ j, X j ω} ≤
      ∏ j, binWeight τ C K (d j) := by
  have ha (j : Fin m) : AEMeasurable (X j) μ := by
    have hb := (hm j).1.aemeasurable.log.div_const τ
    simpa only [Real.log_exp,mul_div_cancel_left₀ _ hτ.ne'] using hb
  have he := hi.mgf_sum₀ (t := τ) ha Finset.univ
  have hp : 0 < mgf (∑ j, X j) μ τ := by
    rw [he]
    exact Finset.prod_pos fun j _ => mgf_pos (hm j).1
  let L := K*m + (1/8)*∑ j, |(d j:ℝ)|
  have hs : -τ*L = ∑ j, -τ*(K+|(d j:ℝ)|/8) := by
    unfold L
    rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,← Finset.sum_div]
    ring
  refine (measureReal_mono ?_).trans
    ((measure_ge_le_exp_mul_mgf L hτ.le (mgf_pos_iff.mp hp)).trans ?_)
  · intro ω hω
    rw [mem_ofPred_eq,Finset.sum_apply]
    exact le_of_lt hω
  rw [he,hs,Real.exp_sum,← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · exact fun _ _ => mul_nonneg (Real.exp_pos _).le mgf_nonneg
  · exact fun j _ => mul_le_mul_of_nonneg_left (hm j).2 (Real.exp_pos _).le

end TetrominoDeposition.Shells.Diameter
