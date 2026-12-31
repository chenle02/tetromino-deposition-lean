/-
Le Chen. Reach of one-cell paths on the line. Book, Chapters 13 and 14. Directions refer to
motion backwards from the output.
-/
module

public import TetrominoDeposition.Cell.OrderedCuts

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {ι Ω : Type*} [LinearOrder ι]
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {A B C D : ι → Set Ω}

lemma trials_mass (ha : cutOrder P A B) (hc : cutOrder P C D)
    (hm : ∀ a, MeasurableSet (A a ∩ B a))
    (hn : ∀ a, MeasurableSet (C a ∩ D a))
    (he : ∀ i j : ι, i ≤ j → P.real (A i ∩ B j) = P.real (C i ∩ D j))
    (s : Finset ι) : P.real (cutTrials A B s) = P.real (cutTrials C D s) := by
  induction s using Finset.induction_on_max with
  | empty => simp [cutTrials]
  | insert a s hx ih =>
    have h := he a a le_rfl
    rcases s.eq_empty_or_nonempty with rfl|hs
    · simpa [cutTrials] using h
    have hi := he (s.max' hs) a (hx _ (s.max'_mem hs)).le
    rw [trials_insert,trials_insert,union_comm,union_comm (C a ∩ D a)]
    have h₁ := measureReal_union_add_inter (μ:=P) (s:=cutTrials A B s) (hm a)
    have h₂ := measureReal_union_add_inter (μ:=P) (s:=cutTrials C D s) (hn a)
    rw [trials_last ha hs hx] at h₁
    rw [trials_last hc hs hx] at h₂
    linarith

omit [LinearOrder ι] in
lemma all_trials [Countable ι] (A B : ι → Set Ω) (P : Measure Ω) :
    P (⋃ i, A i ∩ B i) = ⨆ s : Finset ι, P (cutTrials A B s) := by
  have hm : Monotone (cutTrials A B) := by
    intro s t h
    exact biUnion_subset_biUnion_left h
  rw [← hm.measure_iUnion]
  congr 1
  ext x
  simp only [cutTrials,mem_iUnion]
  constructor
  · rintro ⟨i,hi⟩; exact ⟨{i},i,by simp,hi⟩
  · rintro ⟨_,i,_,hi⟩; exact ⟨i,hi⟩

end TetrominoDeposition.Cell
