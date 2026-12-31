/-
Le Chen. Locate both ends of each panel in bins of the true spatial width. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Diameter.Panels
public import TetrominoDeposition.Shells.Diameter.BinAverage
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Shells.Diameter

/-- The last bin is needed for the displacement charge even though no further panel starts. -/
def binPath (W : ℝ) (p : ℕ → History) : ℕ → ℤ
  | 0 => ⌊((p 0).start:ℝ)/W⌋
  | j+1 => ⌊((p j).finish:ℝ)/W⌋

private lemma bin_start {m : ℕ} {p : ℕ → History}
    (hc : ∀ j, j+1 < m → (p j).finish = (p (j+1)).start)
    (W : ℝ) {j : ℕ} (hj : j < m) : binPath W p j = ⌊((p j).start:ℝ)/W⌋ := by
  cases j with
  | zero => rfl
  | succ j => rw [binPath,hc j hj]

lemma bin_contains {m : ℕ} {p : ℕ → History} {W : ℝ}
    (hc : ∀ j, j+1 < m → (p j).finish = (p (j+1)).start) (hw : 0 < W)
    {j : ℕ} (hj : j < m) :
    ((p j).start:ℝ) ∈ Ico ((binPath W p j:ℝ)*W) ((binPath W p j:ℝ)*W + W) := by
  rw [bin_start hc W hj,← add_one_mul]
  exact ⟨(le_div_iff₀ hw).mp (Int.floor_le _),(div_lt_iff₀ hw).mp (Int.lt_floor_add_one _)⟩

lemma bin_change {m : ℕ} {p : ℕ → History} {W : ℝ}
    (hc : ∀ j, j+1 < m → (p j).finish = (p (j+1)).start) (hw : 0 < W)
    {j : ℕ} (hj : j < m) :
    |(binPath W p (j+1):ℝ)-binPath W p j| ≤ |((p j).displacement:ℝ)|/W + 1 := by
  have h (x y : ℝ) : |(⌊x⌋:ℝ)-⌊y⌋| ≤ |x-y| + 1 := by
    rw [abs_le]
    exact ⟨by linarith only [Int.lt_floor_add_one x,Int.floor_le y,neg_le_abs (x-y)],
      by linarith only [Int.floor_le x,Int.lt_floor_add_one y,le_abs_self (x-y)]⟩
  rw [binPath,bin_start hc W hj,History.displacement,Int.cast_sub]
  have hh := h (((p j).finish:ℝ)/W) (((p j).start:ℝ)/W)
  rwa [← sub_div,abs_div,abs_of_pos hw] at hh

end TetrominoDeposition.Shells.Diameter
