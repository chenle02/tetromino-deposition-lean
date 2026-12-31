/-
Le Chen. First step of the moments. Many failures among independent tests. Book, Chapter
16.
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Exchange.Moments

/-- Sum over the subsets of size m that fail together. -/
theorem many_failures {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {A : ι → Set Ω}
    (hA : iIndepSet A P) (s : Finset ι) {ξ : ℝ≥0∞} (hξ : ∀ i ∈ s, P (A i) ≤ ξ) (m : ℕ) :
    P {ω | ∃ T ⊆ s, m ≤ T.card ∧ ∀ i ∈ T, ω ∈ A i} ≤ 2^s.card * ξ^m := by
  have hsub : {ω | ∃ T ⊆ s, m ≤ T.card ∧ ∀ i ∈ T, ω ∈ A i} ⊆
      ⋃ T ∈ s.powersetCard m, ⋂ i ∈ T, A i := by
    rintro ω ⟨T,hT,hm,hω⟩
    obtain ⟨T',h1,h2⟩ := Finset.exists_subset_card_eq hm
    simp only [mem_iUnion,mem_iInter]
    exact ⟨T',Finset.mem_powersetCard.mpr ⟨h1.trans hT,h2⟩,fun i hi => hω i (h1 hi)⟩
  calc _ ≤ ∑ T ∈ s.powersetCard m, P (⋂ i ∈ T, A i) :=
        (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _T ∈ s.powersetCard m, ξ^m := by
        refine Finset.sum_le_sum fun T hT => ?_
        obtain ⟨h1,h2⟩ := Finset.mem_powersetCard.mp hT
        rw [hA.meas_biInter T,← h2]
        exact Finset.prod_le_pow_card _ _ _ fun i hi => hξ i (h1 hi)
    _ = (s.card.choose m : ℝ≥0∞) * ξ^m := by
        rw [Finset.sum_const,Finset.card_powersetCard,nsmul_eq_mul]
    _ ≤ _ := by
        gcongr
        exact_mod_cast Nat.choose_le_two_pow s.card m

end TetrominoDeposition.Exchange.Moments
