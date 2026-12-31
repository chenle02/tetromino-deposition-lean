/-
Le Chen. Local observations of one-cell scores on the line. Book, Chapter 14, physical clock.
-/
module

public import TetrominoDeposition.Cell.PatternContribution

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {A K : Finset ℤ} {i j : ℤ} {p : Tag} {u t r θ : ℝ}

variable {F G : Profile ℝ → ℝ} {T : ℝ}

lemma LocalTest.unchanged (hg : LocalTest A G) (hi : p.1 ∉ A) (u : ℝ) :
    G ∘ siteLaunch u p = G := by
  funext f
  exact hg.agrees _ _ fun _ h => off_site (ne_of_mem_of_not_mem h hi) _ _

lemma LocalTest.enlarge (hg : LocalTest A G) (h : A ⊆ K) (α : unitInterval)
    (u : ℝ) (E : (Profile ℝ → ℝ) → ℝ) :
    localGenerator α u A E G = localGenerator α u K E G := by
  have hsub : tags A ⊆ tags K := fun _ hp =>
    Finset.mem_product.mpr ⟨h (Finset.mem_product.mp hp).1,Finset.mem_univ _⟩
  refine Finset.sum_subset hsub fun p _ hp => ?_
  have hi : p.1 ∉ A := fun h => hp (Finset.mem_product.mpr ⟨h,Finset.mem_univ _⟩)
  rw [hg.unchanged hi,sub_self,mul_zero]

lemma generator_sum (hg : LocalTest A G) (α : unitInterval) (u c : ℝ)
    (E : (Profile ℝ → ℝ) → ℝ) :
    (∑ p ∈ tags (halo A), c * (intensity α p.2:ℝ) * E (G ∘ siteLaunch u p)) =
    c * (localGenerator α u A E G + (halo A).card * E G) := by
  rw [hg.enlarge (self_halo A),localGenerator]
  simp only [mul_sub,Finset.sum_sub_distrib,mul_assoc]
  rw [← Finset.mul_sum,← Finset.sum_mul,tag_sum,sub_add_cancel]

end TetrominoDeposition.Cell
