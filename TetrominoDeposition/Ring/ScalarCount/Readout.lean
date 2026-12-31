/-
Le Chen. Monotone scalar projections of the flat word.
-/
module

public import TetrominoDeposition.Ring.ScalarCount.Target
public import TetrominoDeposition.Ring.CostClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Ring.ScalarCount

variable {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

variable {L : ℕ} [NeZero L] {α : unitInterval} {F : Surface L → ℝ}

omit [IsProbabilityMeasure P] in
lemma moment {H : S → Surface L} (h : Statistics P H)
    (hf : F = mean ∨ ∃ x : ZMod L, F = fun p => p x) :
    MemLp (fun ω => F (H ω)) 2 P := by
  rcases hf with rfl | ⟨x, rfl⟩
  · exact h.2.2.2.1
  · exact h.2.2.1 x

lemma reader (F : Surface L → ℝ) :
    Measurable (fun z : Stream L => fun n => F (height z n)) := by
  apply Measurable.of_eval
  intro n
  simp_rw [height, prefix_list]
  exact (measurable_of_countable (fun w : Fin n → Letter L => F (run (List.ofFn w) 0))).comp
    (Measurable.of_eval fun i => measurable_pi_apply i.val)

lemma grows {Z : S → Stream L} (hl : 3 ≤ L)
    (hz : IID P (letterLaw L (Cell.cellLaw α)) Z)
    (hf : F = mean ∨ ∃ x : ZMod L, F = fun p => p x) :
    ∀ᵐ ω ∂P, Monotone (fun n => F (height (Z ω) n)) := by
  have mono := (cost_observation hl hz hf).1
  filter_upwards [hz.fits_ae (cell_admissible hl α)] with ω h
  refine monotone_nat_of_le_succ fun n => mono ?_
  have hn := h (n + 1)
  rw [List.range_succ, List.map_append, List.map_singleton] at hn
  unfold height
  rw [List.range_succ, List.map_append, List.map_singleton, run_snoc]
  exact launch_grows (fits_snoc hn).2 _

end TetrominoDeposition.Ring.ScalarCount
