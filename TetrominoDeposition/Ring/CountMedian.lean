/-
Le Chen. Both median inequalities for the count, including zero. Book, Chapter 6.
-/
module

public import TetrominoDeposition.Ring.MirrorMass

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

lemma poisson_below (n : ℕ) :
    (poissonMeasure n).real {k | k < n} ≤ 1/2 := by
  let Q := poissonMeasure n
  let p (k : ℕ) := Q.real {k}
  have he (k : ℕ) : p k = poissonTerm k n := by
    simp only [p,Q,poissonMeasure_real_singleton,NNReal.coe_natCast,poissonTerm]
  have hm : (∑ j ∈ Finset.range n, p j) ≤ ∑ j ∈ Finset.range n, p (n+j) := by
    rw [← Finset.sum_range_reflect p n]
    exact Finset.sum_le_sum fun j hj => by
      rw [he,he]
      exact mirror_mass n j (Finset.mem_range.mp hj)
  have hb : (∑ j ∈ Finset.range (n+n), p j) ≤ 1 := by
    unfold p
    rw [sum_measureReal_singleton]
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  rw [Finset.sum_range_add] at hb
  rw [show {k | k < n} = (Finset.range n : Set ℕ) from by ext; simp,← sum_measureReal_singleton]
  change (∑ j ∈ Finset.range n, p j) ≤ 1/2
  linarith

lemma poisson_atMost (n : ℕ) : 1/2 ≤ (poissonMeasure n).real {k | k ≤ n} := by
  rw [show {k | k ≤ n} = (Finset.range (n+1) : Set ℕ) from by ext; simp,
    ← sum_measureReal_singleton]
  simpa only [poissonMeasure_real_singleton,NNReal.coe_natCast,poissonCDF,poissonTerm]
    using half_le_poissonCDF n

lemma count_median {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → ℕ} {n : ℕ} (h : HasLaw N (poissonMeasure n) P) :
    1/2 ≤ P.real {ω | n ≤ N ω} ∧ 1/2 ≤ P.real {ω | N ω ≤ n} := by
  rw [h.measureReal_eq (p := fun k => n ≤ k) (to_countable _).measurableSet,
    h.measureReal_eq (p := fun k => k ≤ n) (to_countable _).measurableSet]
  refine ⟨?_,poisson_atMost n⟩
  rw [show {k | n ≤ k} = {k | k < n}ᶜ from by ext; simp,
    probReal_compl_eq_one_sub (to_countable _).measurableSet]
  linarith [poisson_below n]

end TetrominoDeposition.Ring
