/-
Le Chen. Expected maximum length of a marked strip list. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripMaximumTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Chord

namespace StripMaximum

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n K L : ℕ} {M : Fin n → ℤ → Set Ω}

omit [MeasurableSpace Ω] in
lemma length_le (M : Fin n → ℤ → Set Ω) (K L : ℕ) (ω : Ω) :
    markLength M K L ω ≤ n := by
  refine Finset.sup_le fun j hj => ?_
  by_cases h : ω ∈ markedList M j K L
  · rw [indicator_of_mem h]
    exact Finset.mem_range.mp hj
  · rw [indicator_of_notMem h]
    exact Nat.zero_le _

omit [MeasurableSpace Ω] in
lemma length_ge {j : ℕ} (hj : j < n) {ω : Ω} (he : ω ∈ markedList M j K L) :
    j+1 ≤ markLength M K L ω := by
  unfold markLength
  refine le_trans ?_ (Finset.le_sup (Finset.mem_range.mpr hj))
  rw [indicator_of_mem he]

omit [IsProbabilityMeasure P] in
lemma ae_maximum (hm : ∀ j < n, NullMeasurableSet (markedList M j K L) P) :
    AEMeasurable (markLength M K L) P := by
  suffices h : ∀ s : Finset ℕ, s ⊆ Finset.range n →
      AEMeasurable (fun ω => s.sup fun j =>
        (markedList M j K L).indicator (fun _ => j+1) ω) P from h _ (Finset.Subset.refl _)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _
    simp only [Finset.sup_empty]
    exact aemeasurable_const
  | @insert i s _ ih =>
    intro hs
    simp only [Finset.sup_insert]
    obtain ⟨hi,hsub⟩ := Finset.insert_subset_iff.mp hs
    exact (aemeasurable_const.indicator₀ (hm i (Finset.mem_range.mp hi))).sup (ih hsub)

lemma integrable (hm : ∀ j < n, NullMeasurableSet (markedList M j K L) P) :
    Integrable (fun ω => (markLength M K L ω:ℝ)) P := by
  have hh := (measurable_of_countable (fun j : ℕ => (j:ℝ))).comp_aemeasurable (ae_maximum hm)
  apply (integrable_const (n:ℝ)).mono' hh.aestronglyMeasurable
  filter_upwards with ω
  change ‖(markLength M K L ω:ℝ)‖ ≤ (n:ℝ)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr (length_le M K L ω)

end StripMaximum

end TetrominoDeposition.Cell
