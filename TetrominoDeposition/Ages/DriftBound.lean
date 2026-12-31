/-
Le Chen. Controlling a bounded additive error on a finite interval. Book, Chapter 14.
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ages.Diagram

/-- A bounded nearly additive function vanishing at the right endpoint
is uniformly small. No regularity in the time variable is needed. -/
lemma drift_zero_bound {f : ℝ → ℝ} {r D : ℝ} (hr : 0 ≤ r)
    (hf : f r = 0) (hbd : ∃ M : ℝ, ∀ p ∈ Icc 0 r, |f p| ≤ M)
    (hadd : ∀ p s : ℝ, 0 ≤ p → 0 ≤ s → p + s ≤ r →
      |f (p+s) - f p - f s| ≤ D) :
    ∀ p ∈ Icc 0 r, |f p| ≤ 2 * D := by
  let S := (fun p => |f p|) '' Icc 0 r
  have hne : S.Nonempty := ⟨|f r|, r, ⟨hr, le_rfl⟩, rfl⟩
  have hb : BddAbove S := by
    obtain ⟨M, hM⟩ := hbd
    refine ⟨M, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact hM p hp
  have hsup (p : ℝ) (hp : p ∈ Icc 0 r) : |f p| ≤ sSup S := le_csSup hb ⟨p, hp, rfl⟩
  have hs : sSup S ≤ (sSup S + 2 * D) / 2 := by
    refine csSup_le hne ?_
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨hp₀, hpr⟩ := hp
    rw [abs_le]
    rcases le_or_gt (p+p) r with h | h
    · have he := abs_le.mp (hadd p p hp₀ hp₀ h)
      have ht := abs_le.mp (hsup (p+p) ⟨add_nonneg hp₀ hp₀, h⟩)
      constructor <;> linarith only [he, ht]
    · have hq := sub_nonneg.mpr hpr
      have ht := sub_nonneg.mpr h.le
      have he := hadd p (r-p) hp₀ hq (by linarith)
      have he' := hadd (r-p) (p+p-r) hq ht (by linarith)
      rw [show p + (r-p) = r by ring, hf, abs_le] at he
      rw [show r-p + (p+p-r) = p by ring, abs_le] at he'
      have hu := abs_le.mp (hsup (p+p-r) ⟨ht, by linarith⟩)
      constructor <;> linarith only [he, he', hu]
  exact fun p hp => (hsup p hp).trans (by linarith only [hs])

end TetrominoDeposition.Ages.Diagram
