/-
Le Chen. Strip counts and travel along a chain of pieces. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripTravelLabels

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Cell

open Chord

namespace StripTravel

lemma distance {W : ℕ} {d p q : ℝ} {k : ℤ} (hW : 0 < (W:ℝ))
    (hp : p ∈ Ico ((k:ℝ)*W) (((k:ℝ)+1)*W)) (hd : |p-q| ≤ d) :
    (k - label W q).natAbs ≤ stripAllowance W d := by
  have hq := label_mem hW q
  have hf := span hW hp hq hd
  have hb := span hW hq hp ((abs_sub_comm q p).le.trans hd)
  omega

lemma cuts {W : ℕ} {d p q : ℝ} {k : ℤ} {Z : Set ℝ} (hW : 0 < (W:ℝ))
    (hp : p ∈ Z) (hq : q ∈ Z) (hd : ∀ x ∈ Z, ∀ y ∈ Z, |x-y| ≤ d)
    (hv : ∃ x ∈ Z, x ∈ Ico ((k:ℝ)*W) (((k:ℝ)+1)*W)) :
    (k - label W p).natAbs ≤ stripAllowance W d ∧
    (k - label W q).natAbs ≤ stripAllowance W d := by
  obtain ⟨x,hx,hk⟩ := hv
  exact ⟨distance hW hk (hd x hx p hp), distance hW hk (hd x hx q hq)⟩

end StripTravel

end TetrominoDeposition.Cell
