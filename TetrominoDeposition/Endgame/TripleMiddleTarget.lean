/-
Le Chen. The row after the cut and the pinned profile at the cut. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.RestartTarget
public import TetrominoDeposition.Endgame.TripleAgesTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Endgame

open Graphical

namespace Triple

/-- The height profile at the cut with its value at zero subtracted. -/
def pinnedHeight {Ω : Type*} (data : LocalData Ω) (n : ℕ)
    (w : Ω × Profile ℝ) (i : ℤ) : ℝ :=
  height (data.N w.1) (data.A w.1) n i w.2 - height (data.N w.1) (data.A w.1) n 0 w.2

end Triple

/-- A measurable reader on the restarted clocks has the original row law
and is independent of the pinned output of the first interval. -/
def TripleMiddle.{u} : Prop :=
  ∀ (α : unitInterval) (Ω : Type u) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (data : LocalData Ω)
    (ν : Gaussian.Law) [IsProbabilityMeasure ν],
    MarkedClocks α P data.N data.A → Offers.Pinned ν →
    ∀ (n : ℕ) (g : Counts × Marks → Offers.Row), Measurable g →
    let X := fun ω => (data.N ω, Cell.marks (data.A ω))
    let a := g ∘ X
    let row := g ∘ Cell.resumeAt n ∘ X
    let ρ := P.map a
    let μ := (P.prod ν).map (Triple.pinnedHeight data n)
    let M := (P.prod ν).map (Triple.localMiddle data row n)
    HasLaw a ρ P ∧ HasLaw row ρ P ∧
      M.map (fun s => (s.1, Triple.profile s)) = ρ.prod μ

end TetrominoDeposition.Endgame
