/-
Le Chen. Centred exponential moments and tails at a fixed sticky fraction. Book, Chapters 4
and 14. Time and tilt are physical throughout.
-/
module

public import TetrominoDeposition.Cell.ReadComparison

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {α : unitInterval} {u : ℝ}
  {A : Finset ℤ} {F : Profile ℝ → ℝ}
  {d : (Profile ℝ → ℝ) → ℝ → ℝ} {b : (Profile ℝ → ℝ) → ℝ}
  {s t T ε : ℝ} {n : ℕ}

lemma neighbours_card (A : Finset ℤ) (p : Tag) :
    (neighbours p A).card ≤ A.card + 2 := by
  unfold neighbours
  have h := Finset.card_insert_le (p.1+1) (insert (p.1-1) A)
  have k := Finset.card_insert_le (p.1-1) A
  omega

lemma ReadComparison.contact (h : ReadComparison α u d b)
    (he : 0 < ε) (hw : (T-s)*supportRate ≤ 1)
    (ih : belowFence d b ε s T (n+1)) (hf : LocalRead A F)
    (hk : A.card ≤ 2 * (n+1)) (ht : t ∈ Ico s T)
    (eq : d F t = fence ε (b F) ((n:ℝ)+1) s t) :
    localGenerator α u A (fun G => d G t) F <
      supportRate * ((n:ℝ)+1) * fence ε (b F) ((n:ℝ)+1) s t := by
  have hp := fence_pos he (show 0 < (n:ℝ)+1 by positivity) (b F) s t
  have hk' : (A.card:ℝ) ≤ 2 * ((n:ℝ)+1) := by exact_mod_cast hk
  refine lt_of_le_of_lt (generator_le α ?_) (fence_strict hp (by positivity) hk')
  intro p _
  have hh := ih (hf.after u p) (by have := neighbours_card A p; omega) t ⟨ht.1,ht.2.le⟩
  rw [Nat.cast_succ] at hh
  refine (sub_le_self _ (eq.symm ▸ hp.le : 0 ≤ d F t)).trans (hh.trans ?_)
  refine fence_step he (by simp) (h.step hf p) ?_
  exact (mul_le_mul_of_nonneg_right (show t-s ≤ T-s from by gcongr; exact ht.2.le)
    supportRate_pos.le).trans hw

end TetrominoDeposition.Cell
