/-
Le Chen. Add an integer-anchored interval to a cover. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.Midpoints
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Interior

variable {h : ℝ} {n : ℕ} {Y : Set ℤ}

lemma weight_interval {x z : ℤ} (hx : |(x:ℝ)-z| ≤ h/2) :
    (x:ℝ) ∈ Icc ((z-⌊h/2⌋ : ℤ):ℝ) (((z-⌊h/2⌋ : ℤ):ℝ)+h) := by
  obtain ⟨hl,hr⟩ := abs_le.mp hx
  have h₁ : z-x ≤ ⌊h/2⌋ := by
    rw [Int.le_floor,Int.cast_sub]
    linarith
  have h₂ : (z:ℝ)-x ≤ ⌊h/2⌋ := by exact_mod_cast h₁
  rw [Int.cast_sub]
  exact ⟨by linarith, by linarith [Int.floor_le (h/2)]⟩

lemma weight_extend (z : ℤ) (hc : Covered n h {x ∈ Y | h/2 < |(x:ℝ)-z|}) :
    Covered (n+1) h Y := by
  obtain ⟨L,hL⟩ := hc
  refine ⟨Fin.cons (z-⌊h/2⌋) L,?_⟩
  intro x hx
  rcases le_or_gt |(x:ℝ)-z| (h/2) with h₁ | h₁
  · exact ⟨0,by simpa using (weight_interval h₁)⟩
  obtain ⟨i,hi⟩ := hL x ⟨hx,h₁⟩
  exact ⟨i.succ,by simpa using hi⟩

end TetrominoDeposition.Shells.Interior
