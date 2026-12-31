/-
Le Chen. Two ages and the mean size of a bond on the line. Book, Chapters 8, 12 and 14. Uses
L:exchange-starts (Chapter 10).
-/
module

public import TetrominoDeposition.Cell.UpperProfile

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

def edgeSum (k : ℕ) (f : Profile ℝ) :=
  ∑ i ∈ Finset.Ico (-(k:ℤ)) k, |f (i+1) - f i|

lemma telescope_edges (k : ℕ) (f : Profile ℝ) :
    (∑ i ∈ Finset.Ico (-(k:ℤ)) k, (f (i+1) - f i)) = f k - f (-(k:ℤ)) := by
  simp_rw [← neg_sub (f _) (f (_ + 1))]
  rw [Finset.sum_neg_distrib,Finset.sum_Ico_int_sub,neg_sub]

lemma edgeSum_pair (k : ℕ) (f g h : Profile ℝ)
    (he : ∀ i, |(f-g) (i+1) - (f-g) i| =
      ((h-f) (i+1) - (h-f) i) + ((h-g) (i+1) - (h-g) i)) :
    edgeSum k (f-g) =
      ((h-f) k - (h-f) (-(k:ℤ))) + ((h-g) k - (h-g) (-(k:ℤ))) := by
  unfold edgeSum
  simp_rw [he]
  rw [Finset.sum_add_distrib,telescope_edges,telescope_edges]

lemma edgeSum_le (k : ℕ) {f g h : Profile ℝ} (hf : Monotone (h-f)) (hg : Monotone (h-g)) :
    edgeSum k (f-g) ≤
      ((h-f) k - (h-f) (-(k:ℤ))) + ((h-g) k - (h-g) (-(k:ℤ))) := by
  rw [← telescope_edges,← telescope_edges k (h-g),← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h₁ := hf (show i ≤ i+1 by omega)
  have h₂ := hg (show i ≤ i+1 by omega)
  simp only [Pi.sub_apply] at *
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end TetrominoDeposition.Cell
