/-
Le Chen. Local observations of one-cell scores on the line. Book, Chapter 14, physical clock.
-/
module

public import TetrominoDeposition.Cell.PastObservation

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {b : Bits} {a s t : Time} {u : ℝ} {i j : ℤ} {p : Tag}
  {A K : Finset ℤ} {f : Profile ℝ} {e : Bool}

/-- Reinsert the affine profile to apply the real flow. -/
def withSlope (u : ℝ) (f : Profile ℝ) (i : ℤ) := f i + u * i

lemma physical_step (f : Profile ℝ) (u : ℝ) (p : Tag) :
    realStep (cell p.2) 0 (fun c => withSlope u f (p.1+c)) =
      withSlope u (siteLaunch u p f) p.1 := by
  rcases p with ⟨i,e⟩
  obtain ⟨hf,hr,hw⟩ := cell_data e
  obtain ⟨⟨c,hc,he⟩,hm⟩ := real_row
    (show (0:ℤ) ∈ footprint (cell e) by simp [hf]) (fun c => withSlope u f (i+c))
  have bound (d : ℤ) (hd : d ∈ readers (cell e)) :
      withSlope u f (i+d) + (if d = 0 then (1:ℝ) else 0) ≤
        realStep (cell e) 0 (fun c => withSlope u f (i+c)) := by
    have hl := hm (mem_image_of_mem _ (show d ∈ (readers (cell e) : Set ℤ) from hd))
    simpa only [hw d hd,apply_ite Int.cast,Int.cast_one,Int.cast_zero] using hl
  simp only [hw c hc] at he
  change c ∈ readers (cell e) at hc
  have hz := bound 0 (by rw [hr]; split <;> simp)
  simp only [withSlope,siteLaunch,Function.update_self]
  cases e
  · simp only [hr,Bool.false_eq_true,ite_false,Finset.mem_singleton] at hc
    subst c
    simp only [withSlope,ite_true,add_zero,Int.cast_one] at he
    simp only [Bool.false_eq_true,ite_false]
    linarith
  · have hl := bound (-1) (by simp [hr])
    have hu := bound 1 (by simp [hr])
    simp [hr] at hc
    norm_num only [withSlope,ite_true,Int.cast_add,Int.cast_neg,Int.cast_one,Int.cast_zero,
      add_zero,show (-1:ℤ) ≠ 0 by decide,one_ne_zero,ite_false] at hl hu hz ⊢
    rw [← max_add_add_right,← max_add_add_right]
    apply le_antisymm
    · rcases hc with rfl|rfl|rfl
      · refine le_trans ?_ (le_max_of_le_right (le_max_right _ _))
        norm_num [withSlope,sub_eq_add_neg] at he ⊢
        linarith
      · refine le_trans ?_ (le_max_left _ _)
        norm_num [withSlope] at he ⊢
        linarith
      · refine le_trans ?_ (le_max_of_le_right (le_max_left _ _))
        norm_num [withSlope] at he ⊢
        linarith
    · simp only [sub_eq_add_neg]
      exact max_le (by linarith) (max_le (by linarith) (by linarith))

end TetrominoDeposition.Cell
