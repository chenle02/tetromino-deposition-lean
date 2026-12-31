/-
Le Chen. Local observations of one-cell scores on the line. Book, Chapter 14, physical clock.
-/
module

public import TetrominoDeposition.Cell.LocalCounts

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {A K : Finset ℤ} {i j : ℤ} {p : Tag} {u t r θ : ℝ}

def voidProb (K : Finset ℤ) (a : Time) : ℝ := Real.exp (-(K.card:ℝ) * a)

lemma void_prod (K : Finset ℤ) (a : Time) :
    (∏ _ ∈ K, Real.exp (-(a:ℝ))) = voidProb K a := by
  rw [Finset.prod_const,← Real.exp_natCast_mul,voidProb,mul_neg,neg_mul]

omit [IsProbabilityMeasure P] in
lemma zero_pattern (h : Clocks P N) (K : Finset ℤ) (a : Time) :
    P.real (N ⁻¹' patternOn K a 0) = voidProb K a := by
  rw [pattern_measure h,← void_prod]
  exact Finset.prod_congr rfl fun i _ => by simp [poissonMeasure_real_singleton]

omit [IsProbabilityMeasure P] in
lemma one_pattern (h : Clocks P N) (hi : i ∈ K) (a : Time) :
    P.real (N ⁻¹' patternOn K a (spikeCount i)) = voidProb K a * a := by
  rw [pattern_measure h,← void_prod]
  have eq (j : ℤ) : (poissonMeasure a).real {spikeCount i j} =
      Real.exp (-(a:ℝ)) * (if j = i then (a:ℝ) else 1) := by
    by_cases hji : j = i
    · subst j
      simp [poissonMeasure_real_singleton,spikeCount,mul_comm]
    · simp [poissonMeasure_real_singleton,spikeCount,hji,Ne.symm hji]
  simp only [eq,Finset.prod_mul_distrib,Finset.prod_ite_eq',hi,ite_true]

lemma intensity_sum (α : unitInterval) : ∑ e : Bool, (intensity α e:ℝ) = 1 := by
  have h : fraction α ≤ 1 := α.property.2
  simp [intensity,NNReal.coe_sub h]

lemma cell_weight (α : unitInterval) (e : Bool) :
    (cellLaw α).real {cell e} = (intensity α e : ℝ) := by
  have h : fraction α ≤ 1 := α.property.2
  cases e
  · rw [cellLaw,bernoulliMeasure_real_apply_singleton_right _ (by decide)]
    change 1 - (α:ℝ) = ((1 - fraction α : Time) : ℝ)
    rw [NNReal.coe_sub h]
    rfl
  · exact bernoulliMeasure_real_apply_singleton_left _ (by decide)

end TetrominoDeposition.Cell
