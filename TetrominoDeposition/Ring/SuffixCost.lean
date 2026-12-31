/-
Le Chen. Compare the same final launches with and without a preceding word. Book, Chapters 8
and 17.
-/
module

public import TetrominoDeposition.Ring.RiseAverage
public import TetrominoDeposition.Ring.CostTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} [NeZero L] {α : unitInterval} {Ω : Type*}
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → Stream L}

omit [IsProbabilityMeasure P] in
lemma cell_words (h : IID P (letterLaw L (Cell.cellLaw α)) Z) (j : ℕ) :
    ∀ᵐ u ∂wordLaw L (Cell.cellLaw α) j, cellWord (List.ofFn u) := by
  refine ((h.prefix_law j).ae_iff (p := fun u => cellWord (List.ofFn u))
    (measurable_of_countable _)).mp ?_
  have hall : ∀ᵐ ω ∂P, ∀ k, ∃ e, (Z ω k).2 = Cell.cell e := by
    refine ae_all_iff.mpr fun k => ?_
    refine ((h.2.2 k).ae_iff (p := fun a => ∃ e, a.2 = Cell.cell e)
      (measurable_of_countable _)).mpr (ae_iff_of_countable.mpr ?_)
    rintro ⟨x,g⟩ hg
    by_cases ht : g = Cell.cell true
    · exact ⟨true,ht⟩
    by_cases hf : g = Cell.cell false
    · exact ⟨false,hf⟩
    exfalso
    apply hg
    rw [letterLaw,← singleton_prod_singleton,Measure.prod_prod]
    simp [Cell.cellLaw,bernoulliMeasure,Ne.symm ht,Ne.symm hf]
  filter_upwards [hall] with ω hw a ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  exact hw _

lemma suffix_gain (hL : 3 ≤ L) (α : unitInterval) (u v : List (Letter L)) (hv : cellWord v) :
    nextGain α (run v 0) ≤
      1 + 4 * nextGain α (run (u++v) 0) + 4 * nextGain α (run u 0) := by
  rw [run_append]
  refine nextGain_compare hL α _ _ _ ?_
  have hc := variation_run hL hv (run u 0) 0
  rw [sub_zero] at hc
  have hsym (f g : Surface L) : cyclicVar (f-g) = cyclicVar (g-f) := by
    unfold cyclicVar
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.sub_apply]
    rw [show f (i+1) - g (i+1) - (f i - g i) = -(g (i+1) - f (i+1) - (g i - f i)) by ring,
      abs_neg]
  exact (cyclic_triangle _ _).trans (add_le_add le_rfl ((hsym _ _).trans_le hc))

end TetrominoDeposition.Ring
