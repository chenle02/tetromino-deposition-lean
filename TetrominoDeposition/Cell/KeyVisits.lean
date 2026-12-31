/-
Le Chen. Adaptive reassignment on a finite interval of line clocks, with the ranks of the launches
on a ring of L sites (`Ring.sites`, `Ring.anchor`). The competition argument follows the suggestion
described in S:power-competition (Book, Chapter 13), from the Hexagon preprint on planar
first-passage percolation contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.FiniteReassignmentTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {L : ℕ} [NeZero L] {n : Counts} {t u : Time} {i : ZMod L} {j k : ℕ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

omit [NeZero L] in
lemma key_step (A : ℕ → ZMod L) (h : j < k) (he : A j = A k) :
    (keyAt A j).2 < (keyAt A k).2 := by
  unfold keyAt
  simp only [he]
  apply Finset.card_lt_card
  refine ⟨Finset.filter_subset_filter _ (Finset.range_mono h.le),?_⟩
  intro hs
  have hm := hs (show j ∈ (Finset.range k).filter (fun x => A x = A k)
    from Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h,he⟩)
  exact (Finset.notMem_range_self (n:=j)) (Finset.mem_filter.mp hm).1

lemma key_inj (A : ℕ → ZMod L) : Injective (keyAt A) := by
  intro j k he
  have h₁ : ((A j).val : ℤ) = (A k).val := congrArg Prod.fst he
  have hs : A j = A k := ZMod.val_injective L (by exact_mod_cast h₁)
  have h₂ := congrArg Prod.snd he
  rcases lt_trichotomy j k with h|h|h
  · exact False.elim ((key_step A h hs).ne h₂)
  · exact h
  exact False.elim ((key_step A h hs.symm).ne h₂.symm)

lemma key_meas (k : ℕ) :
    Measurable fun A : ℕ → ZMod L => keyAt A k := by
  refine ((measurable_of_countable (fun x : ZMod L => (x.val : ℤ))).comp
    (measurable_pi_apply k)).prodMk ?_
  simp_rw [Finset.card_filter]
  exact Finset.measurable_fun_sum _ fun j _ =>
    Measurable.ite (measurableSet_eq_fun (measurable_pi_apply j) (measurable_pi_apply k))
      measurable_const measurable_const

end Competition

end TetrominoDeposition.Cell
