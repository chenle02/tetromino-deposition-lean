/-
Le Chen. Strip counts and travel along a chain of pieces. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripTravelTarget

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Cell

open Chord

namespace StripTravel

variable {W : ℕ} {d p q : ℝ} {k l : ℤ}

/-- The strip containing a shared cut position. -/
def label (W : ℕ) (p : ℝ) : ℤ := ⌊p / (W:ℝ)⌋

lemma label_mem (hW : 0 < (W:ℝ)) (p : ℝ) :
    p ∈ Ico ((label W p:ℝ)*W) (((label W p:ℝ)+1)*W) := by
  exact ⟨(le_div_iff₀ hW).mp (Int.floor_le _),
    (div_lt_iff₀ hW).mp (Int.lt_floor_add_one _)⟩

lemma span (hW : 0 < (W:ℝ)) (hp : p ∈ Ico ((k:ℝ)*W) (((k:ℝ)+1)*W))
    (hq : q ∈ Ico ((l:ℝ)*W) (((l:ℝ)+1)*W)) (hd : |p-q| ≤ d) :
    k - l + 1 ≤ (stripAllowance W d : ℤ) := by
  have ha := (le_div_iff₀ hW).mpr hp.1
  have hb := (div_lt_iff₀ hW).mpr hq.2
  have hc := div_le_div_of_nonneg_right ((abs_le.mp hd).2) hW.le
  rw [sub_div] at hc
  have hf : (k:ℝ) - l + 1 ≤ (stripAllowance W d:ℝ) := by
    unfold stripAllowance
    push_cast
    linarith [Nat.le_ceil (d / (W:ℝ))]
  exact_mod_cast hf

end StripTravel

end TetrominoDeposition.Cell
