/-
Le Chen. L:large-words. Book, Chapter 7. Choose a most probable interacting mark among the 38
possibilities.
-/
module

public import TetrominoDeposition.FiniteRing.LargeWordsTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.FiniteRing.Large

open Graphical TetrominoDeposition.Ring MeasureTheory

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
lemma exists_heavy (μ : Measure Mark) [IsProbabilityMeasure μ] : ∃ g, Heavy μ g := by
  let S := Finset.univ.filter fun g : Mark => g.2 = true ∨ ∃ j ∈ footprint g, 0 < j
  have hc : S.card = 38 := by
    unfold S
    decide
  have hS : {g | Cell.interacting g} = (S : Set Mark) := by
    ext g
    simp [S, Cell.interacting]
  have hne : S.Nonempty := Finset.card_pos.mp (by rw [hc]; decide)
  obtain ⟨g, hg, hm⟩ := S.exists_max_image (fun i => μ.real {i}) hne
  refine ⟨g, (Finset.mem_filter.mp hg).2, ?_⟩
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 38)).mpr
  calc
    interactionMass μ = ∑ i ∈ S, μ.real {i} := by
      rw [interactionMass, hS, sum_measureReal_singleton]
    _ ≤ ∑ _i ∈ S, μ.real {g} := Finset.sum_le_sum hm
    _ = μ.real {g} * 38 := by norm_num [Finset.sum_const, hc, nsmul_eq_mul, mul_comm]

end TetrominoDeposition.FiniteRing.Large
