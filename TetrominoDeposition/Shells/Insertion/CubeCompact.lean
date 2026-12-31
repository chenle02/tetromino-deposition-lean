/-
Le Chen. S6 insertion. Simultaneous finite-coordinate constraints by compactness. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Insertion.CubeLift

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Shells.Insertion

variable {J : Type}

lemma cube_order_closed :
    IsClosed {w : CubeBits J × CubeBits J | w.1 ≤ w.2} := by
  let : OrderClosedTopology Bool := ⟨isClosed_discrete _⟩
  exact isClosed_le_prod

/-- Compactness yields a single ordered law fitting every finite restriction. -/
lemma cube_all_fits [Countable J] (μ ν : Measure (CubeBits J))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ A : Set (CubeBits J), MeasurableSet A → IsUpperSet A → μ.real A ≤ ν.real A) :
    ∃ ρ, ∀ I : Finset J, CubeFit μ cubeFirst I ρ ∧ CubeFit ν cubeSecond I ρ := by
  classical
  let : CompactSpace (CubePairs J) :=
    isCompact_iff_compactSpace.mp (cube_order_closed (J := J)).isCompact
  let t (I : Finset J) := {ρ | CubeFit μ cubeFirst I ρ ∧ CubeFit ν cubeSecond I ρ}
  have closed (I : Finset J) : IsClosed (t I) :=
    (CubeFit.closed (μ := μ) cube_first_cont I).inter
      (CubeFit.closed (μ := ν) cube_second_cont I)
  have mono {I K : Finset J} (hi : I ⊆ K) : t K ⊆ t I := by
    rintro ρ ⟨h₁,h₂⟩
    exact ⟨h₁.mono cube_first_cont hi,h₂.mono cube_second_cont hi⟩
  have hd : Directed (· ⊇ ·) t := fun I K =>
    ⟨I ∪ K,mono Finset.subset_union_left,mono Finset.subset_union_right⟩
  have hn : ∀ I : Finset J, (t I).Nonempty := cube_fits μ ν h
  obtain ⟨ρ,hρ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    t hd hn (fun I => (closed I).isCompact) closed
  exact ⟨ρ,Set.mem_iInter.mp hρ⟩

end TetrominoDeposition.Shells.Insertion
