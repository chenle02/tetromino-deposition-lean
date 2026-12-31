/-
Le Chen. Local observations of one-cell scores on the line. Book, Chapter 14, physical clock.
-/
module

public import TetrominoDeposition.Cell.GeneratorTarget
public import TetrominoDeposition.Cell.BondsClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {A K : Finset ℤ} {i j : ℤ} {p : Tag} {u t r θ : ℝ}

/-- Sites which an update at a member of A may read. -/
def halo (A : Finset ℤ) := A ∪ A.image (· + 1) ∪ A.image (· - 1)

def neighbours (p : Tag) (A : Finset ℤ) := insert (p.1+1) (insert (p.1-1) A)

lemma self_halo (A : Finset ℤ) : A ⊆ halo A :=
  fun _ hi => Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl hi)))

lemma plus_halo (h : i ∈ A) : i+1 ∈ halo A :=
  Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inr (Finset.mem_image_of_mem _ h))))

lemma minus_halo (h : i ∈ A) : i-1 ∈ halo A :=
  Finset.mem_union.mpr (.inr (Finset.mem_image_of_mem _ h))

lemma at_site (u : ℝ) (p : Tag) (h : Profile ℝ) :
    siteLaunch u p h p.1 = if p.2 then max (h p.1 + 1)
      (max (h (p.1+1) + u) (h (p.1-1) - u)) else h p.1 + 1 := by
  simp [siteLaunch]

lemma off_site (hi : i ≠ p.1) (u : ℝ) (h : Profile ℝ) :
    siteLaunch u p h i = h i := by simp [siteLaunch,hi]

lemma launch_meas (u : ℝ) (p : Tag) : Measurable (siteLaunch u p) := by
  refine Measurable.of_eval fun i => ?_
  by_cases hi : i = p.1
  · simp only [hi,at_site]
    split <;> fun_prop
  · simp only [off_site hi]
    fun_prop

lemma launch_mono (u : ℝ) (p : Tag) : Monotone (siteLaunch u p) := by
  intro f g h i
  by_cases hi : i = p.1
  · rw [hi,at_site,at_site]
    split
    · exact max_le_max (add_le_add_left (h _) _) (max_le_max
        (add_le_add_left (h _) _) (sub_le_sub (h _) le_rfl))
    · exact add_le_add_left (h _) _
  · rw [off_site hi,off_site hi]
    exact h i

lemma launch_increases (u : ℝ) (p : Tag) (h : Profile ℝ) : h ≤ siteLaunch u p h := by
  intro i
  by_cases hi : i = p.1
  · rw [hi,at_site]
    split
    · exact le_trans (by linarith) (le_max_left _ _)
    · linarith
  · exact (off_site hi u h).ge

end TetrominoDeposition.Cell
