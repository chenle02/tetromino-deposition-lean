/-
Le Chen. Row 7C: the velocity transfer of T:rc-powers at the same T. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.Crossover.Target

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Ring

open Graphical Crossover

/-- Row 7C. The line velocity is the same function on any two spaces with
marked clocks of the same density, in any two universes. So the matching
equation and the line speed bound of `Ring.Crossover`, once they hold on one
marked realization at some T, c and C, hold at the same T, c and C on every
marked realization in universe u. -/
def VelocityTransfer.{u, w} : Prop :=
  ∀ (α : unitInterval) (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks α P N M →
    (∀ (S : Type u) [MeasurableSpace S] (Q : Measure S) [IsProbabilityMeasure Q]
      (N' : S → Counts) (M' : S → Cell.Bits), MarkedClocks α Q N' M' →
      Cell.velocity Q N' (Cell.marks ∘ M') = Cell.velocity P N (Cell.marks ∘ M)) ∧
    ∀ (L : ℕ) [NeZero L] (T c C : ℝ),
      let l := (L : ℝ)
      let small := l * launchSpeed L (Cell.cellLaw α)
      let v := Cell.velocity P N (Cell.marks ∘ M)
      T * (v (1 / Real.sqrt l) - v 0) = Real.sqrt l → bounds c C (v 0 - small) (1/l) →
      ∀ (S : Type u) [MeasurableSpace S] (Q : Measure S) [IsProbabilityMeasure Q]
        (N' : S → Counts) (M' : S → Cell.Bits), MarkedClocks α Q N' M' →
        let v' := Cell.velocity Q N' (Cell.marks ∘ M')
        T * (v' (1 / Real.sqrt l) - v' 0) = Real.sqrt l ∧ bounds c C (v' 0 - small) (1/l)

end TetrominoDeposition.Ring
