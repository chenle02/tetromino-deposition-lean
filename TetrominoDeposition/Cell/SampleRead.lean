module

public import TetrominoDeposition.Cell.SampleGrid

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

/-- The tags may repeat, and the schedule includes time zero. -/
lemma read_samples (J : Finset Sample) :
    ∃ (S : Finset Tag) (m : ℕ) (g : Bins (S × Fin m)) (f : (S × Fin m → ℕ) → J → ℕ),
    ∀ (x : ClockField), (∀ p, x p 0 = 0 ∧ Monotone (x p)) →
      f (g.counts x) = J.restrict (flatField x) := by
  classical
  let S := J.image Prod.fst
  let T := J.image Prod.snd
  obtain ⟨t,h₀,ht,hT⟩ := schedule T
  let p (j : J) : S := ⟨j.val.1,Finset.mem_image_of_mem _ j.property⟩
  let r (j : J) : T := ⟨j.val.2,Finset.mem_image_of_mem _ j.property⟩
  choose k hk using fun j => hT (r j)
  let m := Finset.univ.sup k
  refine ⟨S,m,sampleGrid S m ht,fun y j => gridSum S m y (p j) (k j),?_⟩
  intro x hx
  funext j
  have hle : k j ≤ m := Finset.le_sup (f := k) (Finset.mem_univ j)
  exact (gridSum_correct S m ht h₀ hx (p j) hle).trans (congrArg (x (p j)) (hk j))

end TetrominoDeposition.Cell
