/-
Le Chen. Read the two speed bounds with their different quantifiers. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalCrossover.Target

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Ring.ConditionalCrossover

open Graphical Crossover

/-- Read the increment x between ring speeds on one marked experiment.
The match and the comparison to the line hold on every realization. -/
lemma speed_bounds.{u} {α : unitInterval} {l T x y c C : ℝ} (witness : InputsExist.{u} α)
    (read : ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
      (N : S → Counts) (M : S → Cell.Bits), MarkedClocks α P N M →
        let v := Cell.velocity P N (Cell.marks ∘ M)
        T * (v (1 / Real.sqrt l) - v 0) = Real.sqrt l ∧
        bounds c C x (1/l) ∧ bounds c C (v 0 - y) (1/l)) :
    bounds c C x (1/l) ∧
    ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
      (N : S → Counts) (M : S → Cell.Bits), MarkedClocks α P N M →
        let v := Cell.velocity P N (Cell.marks ∘ M)
        T * (v (1 / Real.sqrt l) - v 0) = Real.sqrt l ∧
        bounds c C (v 0 - y) (1/l) := by
  constructor
  · obtain ⟨S,m,P,hp,N,M,hm⟩ := witness
    exact (read S P N M hm).2.1
  · intro S _ P _ N M hm
    obtain ⟨eq,_,line⟩ := read S P N M hm
    exact ⟨eq,line⟩

end TetrominoDeposition.Ring.ConditionalCrossover
