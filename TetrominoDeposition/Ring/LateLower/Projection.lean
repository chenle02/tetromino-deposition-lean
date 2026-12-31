/-
Le Chen. Projection onto independent low-event indicators. Book L:rc-late, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.LateLower.Target
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Late

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ι : Type*} {s : Finset ι} {E : ι → Set Ω}

private lemma indicator_variance (he : ∀ i ∈ s, MeasurableSet (E i))
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → P.real (E i ∩ E j) = P.real (E i) * P.real (E j)) :
    let I := fun i => (E i).indicator (1 : Ω → ℝ)
    variance (∑ i ∈ s, I i) P ≤ ∑ i ∈ s, P.real (E i) := by
  intro I
  have hi : ∀ i ∈ s, MemLp (I i) 2 P :=
    fun i h => (memLp_const (1 : ℝ)).indicator (he i h).nullMeasurableSet
  rw [variance_sum' hi]
  refine Finset.sum_le_sum fun i h => ?_
  rw [Finset.sum_eq_single_of_mem i h]
  · rw [covariance_eq_sub (hi i h) (hi i h)]
    unfold I
    rw [← Set.inter_indicator_one,inter_self,integral_indicator_one (he i h)]
    exact sub_le_self _ (mul_self_nonneg _)
  · intro j hj hji
    rw [covariance_eq_sub (hi i h) (hi j hj)]
    unfold I
    rw [← Set.inter_indicator_one,integral_indicator_one ((he i h).inter (he j hj)),
      integral_indicator_one (he i h),integral_indicator_one (he j hj),
      hs i h j hj hji.symm,sub_self]

/-- Project against the sum of the centred indicators with coefficient
−A. This avoids dividing by the variance of any individual indicator. -/
lemma project {X : Ω → ℝ} (hx : MemLp X 2 P) {A : ℝ} (hA : 0 < A)
    (he : ∀ i ∈ s, MeasurableSet (E i))
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → P.real (E i ∩ E j) = P.real (E i) * P.real (E j))
    (hd : ∀ i ∈ s, (∫ ω in E i, X ω ∂P) ≤ P.real (E i) * ((∫ ω, X ω ∂P) - A)) :
    A^2 * ∑ i ∈ s, P.real (E i) ≤ variance X P := by
  let I := fun i => (E i).indicator (1 : Ω → ℝ)
  let J := ∑ i ∈ s, I i
  have hi : ∀ i ∈ s, MemLp (I i) 2 P :=
    fun i h => (memLp_const (1 : ℝ)).indicator (he i h).nullMeasurableSet
  have hj : MemLp J 2 P := memLp_finsetSum' s hi
  have hv : variance J P ≤ ∑ i ∈ s, P.real (E i) := indicator_variance he hs
  have hc : covariance X J P ≤ -A * ∑ i ∈ s, P.real (E i) := by
    unfold J
    rw [covariance_sum_right' hi hx,Finset.mul_sum]
    refine Finset.sum_le_sum fun i h => ?_
    have eq : X * I i = (E i).indicator X := by
      funext ω
      by_cases hω : ω ∈ E i <;> simp [I,hω]
    have hm : (∫ ω, I i ω ∂P) = P.real (E i) := integral_indicator_one (he i h)
    rw [covariance_eq_sub hx (hi i h),eq,integral_indicator (he i h),hm]
    linarith only [hd i h]
  have hn := variance_nonneg (X + A • J) P
  rw [variance_add hx (hj.const_smul A),covariance_smul_right,variance_smul] at hn
  linarith only [hn,mul_le_mul_of_nonneg_left hc hA.le,
    mul_le_mul_of_nonneg_left hv (sq_nonneg A)]

end TetrominoDeposition.Ring.Late
