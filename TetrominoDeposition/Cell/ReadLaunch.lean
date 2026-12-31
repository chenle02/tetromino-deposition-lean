/-
Le Chen. Local observations of one-cell scores on the line. Book, Chapter 14, physical clock.
-/
module

public import TetrominoDeposition.Cell.SingleLaunch

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {A K : Finset ℤ} {i j : ℤ} {p : Tag} {u t r θ : ℝ}

lemma launch_add (u : ℝ) (p : Tag) (f : Profile ℝ) (a : ℝ) :
    siteLaunch u p (fun i => f i + a) = fun i => siteLaunch u p f i + a := by
  funext i
  by_cases hi : i = p.1
  · simp only [hi,at_site]
    split
    · simp only [← max_add_add_right]
      congr 1
      · ring
      · congr 1 <;> ring
    · ring
  · rw [off_site hi,off_site hi]

variable {F : Profile ℝ → ℝ}

lemma LocalRead.after (hf : LocalRead A F) (u : ℝ) (p : Tag) :
    LocalRead (neighbours p A) (F ∘ siteLaunch u p) := by
  refine ⟨hf.nonempty.mono (fun i hi => by simp [neighbours,hi]),
    hf.measurable.comp (launch_meas _ _),?_,hf.mono.comp (launch_mono _ _),?_⟩
  · intro f g h
    apply hf.agrees
    intro i hi
    have hi' : i ∈ A := hi
    have e := h (show i ∈ (neighbours p A : Set ℤ) by simp [neighbours,hi'])
    by_cases he : i = p.1
    · subst i
      rw [at_site,at_site,e,
        h (show p.1+1 ∈ (neighbours p A : Set ℤ) by simp [neighbours]),
        h (show p.1-1 ∈ (neighbours p A : Set ℤ) by simp [neighbours])]
    · rw [off_site he,off_site he,e]
  · intro f c
    simp only [comp_apply,launch_add,hf.add_const]

lemma LocalRead.outside (hf : LocalRead A F) (hi : p.1 ∉ A) (u : ℝ) :
    F ∘ siteLaunch u p = F := by
  funext f
  exact hf.agrees _ _ fun _ h => off_site (ne_of_mem_of_not_mem h hi) _ _

end TetrominoDeposition.Cell
