/-
Le Chen. Proof of `KernelSupply` (Ages/InputTarget.lean): every realization of a fraction
satisfies the kernel input. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.KernelAssociation

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Ages

universe v

theorem kernelSupply : KernelSupply.{v} := by
  intro α h Ω _ X _
  refine ⟨X.kernel_search, fun a _ p _ i => X.kernel_shift_law a p i, fun p _ => ?_,
    fun p _ u w s t => X.kernel_assoc h p u w s t⟩
  obtain ⟨hm, hr⟩ := Diagram.kernel_reader X h p
  exact ⟨Diagram.reads (X.physical p), hm, hr⟩

end TetrominoDeposition.Ages
