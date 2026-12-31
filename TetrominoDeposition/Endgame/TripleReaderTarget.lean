/-
Le Chen. A single incoming row on the clocks of each gain. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleMiddleTarget

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace TetrominoDeposition.Endgame

open Graphical

namespace Triple

/-- Reachability and centered passage from i to zero in (0,n].
Measurability is required on the entire space of records. -/
def ReadsPassage (v : ℝ) (g : ℕ → Counts × Marks → Offers.Row) : Prop :=
  (∀ n, Measurable (g n)) ∧
  ∀ (n : ℕ) (N : Counts), good N → ∀ (b : Marks) (i : ℤ),
    (Cell.passage N b 0 n i 0 = ⊥ → g n (N, b) i = (false, 0)) ∧
    ∀ q : ℤ, Cell.passage N b 0 n i 0 = ↑q →
      g n (N, b) i = (true, (q : ℝ) - n * v)

end Triple

/-- The same reader gives both physical costs at every radius.
At the common radius their rapid decay follows from LocalBounds. -/
def TripleReader.{u} : Prop :=
  ∀ v : ℝ, (∃ g, Triple.ReadsPassage v g) ∧
    ∀ g, Triple.ReadsPassage v g →
    ∀ (α : unitInterval) (Ω : Type u) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (data : LocalData Ω)
      (ν : Gaussian.Law) [IsProbabilityMeasure ν],
    data.v = v → MarkedClocks α P data.N data.A → Offers.Pinned ν →
    let X := fun ω => (data.N ω, Cell.marks (data.A ω))
    let a := fun n => g n ∘ X
    let row := fun n => g n ∘ Cell.resumeAt n ∘ X
    let ρ := fun n => P.map (a n)
    let m := fun n => Triple.localMiddle data (row n) n
    let f := fun n => Triple.localFresh data (a n) n
    (∀ n r : ℕ, (∀ᵐ z ∂ρ n, (Offers.sites r z).Nonempty) ∧
      ∀ᵐ w ∂P.prod ν,
        Triple.readFresh r (f n w) .loss = data.loss .start n 0 r w ∧
        0 ≤ Triple.readMiddle r (m n w) .loss ∧
        Triple.readMiddle r (m n w) .loss ≤ data.loss .path (2 * (n : Time)) 0 r w) ∧
    ∀ ε : ℝ, 0 < ε → (∀ᶠ n : ℕ in atTop, 1 ≤ data.B n) → LocalBounds P data ν →
    let r := Doubling.radius data.B ε
    let M := fun n => (P.prod ν).map (m n)
    let F := fun n => (P.prod ν).map (f n)
    Triple.RapidLosses (fun n => (M n).map (Triple.readMiddle (r n)))
      (fun n => (F n).map (Triple.readFresh (r n)))

end TetrominoDeposition.Endgame
