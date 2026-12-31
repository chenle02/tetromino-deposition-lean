/-
Le Chen. Measurability and transport of the marked list maximum. Book, Chapter 14
L:power-median.
-/
module

public import TetrominoDeposition.Cell.StripMarkedTarget
public import TetrominoDeposition.Cell.StripMaximumLength

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripMarked

variable {n : ℕ} {A S : ℝ} {D : Fin n → ℤ → Film → ℝ}

lemma mark_meas (hm : ∀ k i, Measurable (D k i)) (k : Fin n) (i : ℤ) :
    MeasurableSet (stripMark D A S k i) :=
  measurableSet_lt measurable_const (by simpa only [Real.norm_eq_abs] using (hm k i).norm)

lemma length_int {ρ : Measure Film} [IsProbabilityMeasure ρ]
    (hm : ∀ k i, Measurable (D k i)) (K d : ℕ) :
    Integrable (fun f => (markLength (stripMark D A S) K d f : ℝ)) ρ := by
  apply StripMaximum.integrable
  intro j _
  apply MeasurableSet.nullMeasurableSet
  let M := stripMark D A S
  have he : markedList M j K d = ⋃ p ∈ stripLists n j K d, ⋂ i, M (p.1 i) (p.2 i) := by
    ext f
    simp only [markedList,mem_ofPred_eq,mem_iUnion,mem_iInter,exists_prop]
  rw [he]
  exact MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iInter fun i => mark_meas hm _ _

lemma length_eq {Ω : Type} {Y : Fin n → ℤ → Ω → ℝ} {f : Film} {g : Ω}
    (he : ∀ k i, D k i f = Y k i g) (K d : ℕ) :
    markLength (stripMark D A S) K d f = markLength (stripMark Y A S) K d g := by
  unfold markLength
  apply Finset.sup_congr rfl
  intro j _
  have h : f ∈ markedList (stripMark D A S) j K d ↔
      g ∈ markedList (stripMark Y A S) j K d := by
    simp only [markedList,stripMark,mem_ofPred_eq,he]
  by_cases e : f ∈ markedList (stripMark D A S) j K d
  · rw [indicator_of_mem e,indicator_of_mem (h.mp e)]
  · rw [indicator_of_notMem e,indicator_of_notMem (mt h.mpr e)]

end StripMarked

end TetrominoDeposition.Cell
