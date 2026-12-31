/-
Le Chen. Row 7C: proof of `Ring.VelocityTransfer` from `Cell.velocityLaw`.
-/
module

public import TetrominoDeposition.Ring.VelocityTransfer.Target
public import TetrominoDeposition.Cell.VelocityLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Ring

open Graphical Crossover

theorem velocityTransfer : VelocityTransfer.{u, w} := by
  intro α Ω _ P _ N M hm
  have eq : ∀ (S : Type u) [MeasurableSpace S] (Q : Measure S) [IsProbabilityMeasure Q]
      (N' : S → Counts) (M' : S → Cell.Bits), MarkedClocks α Q N' M' →
      Cell.velocity Q N' (Cell.marks ∘ M') = Cell.velocity P N (Cell.marks ∘ M) :=
    fun S _ Q _ N' M' hq => funext fun u =>
      Cell.velocityLaw α S Q N' M' Ω P N M hq hm .output u
  refine ⟨eq, ?_⟩
  intro L _ T c C l small v hmatch hbd S _ Q _ N' M' hq
  simp only
  rw [eq S Q N' M' hq]
  exact ⟨hmatch, hbd⟩

end TetrominoDeposition.Ring
