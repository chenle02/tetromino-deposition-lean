/-
Le Chen. Mean and deviation of a sample average. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.FixedVarianceSquare

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Cell.PhysicalExcess

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The average of m independent scores of law Y has the same mean
and absolute deviation at most C / √m for an L² bound C. -/
lemma join_average {m : ℕ} {Y : Ω → ℝ} {C : ℝ} (hn : 1 ≤ m) (hC : 0 < C)
    (hi : MemLp Y 2 P) (h2 : (∫ ω, (Y ω)^2 ∂P) ≤ C^2)
    {A : Fin m → Ω → ℝ} (hl : ∀ i, IdentDistrib (A i) Y P P) (hd : iIndepFun A P) :
    let Z := fun ω => (m : ℝ)⁻¹ * (∑ i, A i) ω
    Integrable Z P ∧ (∫ ω, Z ω ∂P) = (∫ ω, Y ω ∂P) ∧
      FixedVariance.deviation P Z ≤ C / Real.sqrt (m : ℝ) := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m from hn)
  have hA (i : Fin m) : MemLp (A i) 2 P := (hl i).memLp_iff.mpr hi
  have hZ := (memLp_finsetSum' Finset.univ (fun i _ => hA i)).const_mul (m : ℝ)⁻¹
  refine ⟨hZ.integrable (by norm_num), ?_, ?_⟩
  · simp only [integral_const_mul, Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _ => (hA i).integrable (by norm_num))]
    simp only [fun i => (hl i).integral_eq, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hm.ne']
  · have hv : variance (∑ i, A i) P = (m : ℝ) * variance Y P := by
      rw [IndepFun.variance_sum (fun i _ => hA i) (fun _ _ _ _ hij => hd.indepFun hij)]
      simp only [fun i => (hl i).variance_eq, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    have hu : variance Y P ≤ C^2 :=
      (variance_le_expectation_sq hi.aestronglyMeasurable).trans h2
    apply le_of_sq_le_sq _ (by positivity)
    refine (FixedVariance.dev_sq hZ).trans ?_
    rw [variance_const_mul, hv, div_pow, Real.sq_sqrt hm.le]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu hm.le)
      (sq_nonneg (m : ℝ)⁻¹)).trans_eq ?_
    field_simp

end TetrominoDeposition.Cell.PhysicalExcess
