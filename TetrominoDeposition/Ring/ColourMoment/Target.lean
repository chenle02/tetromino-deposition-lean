/-
Le Chen. Fourth norms of centred sums within colours and of the spatial mean. Book, Chapter
17.
-/
module

public import TetrominoDeposition.Ring.ModelTarget
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Ring

/-- Given a colouring, independence is required only within each colour.
The bound counts the available colours, including unused ones. -/
def ColourMoment.{u} : Prop :=
  ∀ (L : ℕ) [NeZero L] (k : ℕ) (colour : ZMod L → Fin k)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ZMod L → Ω → ℝ) (h : ℝ), 0 ≤ h →
    (∀ i, MemLp (X i) 4 P) → (∀ i, (∫ ω, X i ω ∂P) = 0) →
    (∀ i, lpNorm (X i) 4 P ≤ h) →
    let s := fun c => Finset.univ.filter (fun i => colour i = c)
    (∀ c, iIndepFun (fun i : ↥(s c) => X i.val) P) →
    (∀ c, MemLp (∑ i ∈ s c, X i) 4 P ∧
      lpNorm (∑ i ∈ s c, X i) 4 P ≤ 2 * h * Real.sqrt (s c).card) ∧
    let Y := fun ω => mean (fun i => X i ω)
    MemLp Y 4 P ∧ lpNorm Y 4 P ≤ 2 * h * Real.sqrt ((k : ℝ) / L)

end TetrominoDeposition.Ring
