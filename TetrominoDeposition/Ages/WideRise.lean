/-
Le Chen. The second moment on a constant multiple of the tested radius. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.WideRiseSites
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Ages.Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {u r w D : ℝ} {N : ℕ}

/-- Cover from the leftmost lattice site. The final interval includes
the right endpoint even at exact multiples of the radius. -/
lemma wide_rise_sq (h : LineInput.{v}) (hw : 0 < w) (hN : 1 ≤ N)
    (hi : Integrable (fun ω => (X.rise u r w ω)^2) X.law)
    (he : (∫ ω, (X.rise u r w ω)^2 ∂X.law) ≤ D^2) :
    Integrable (fun ω => (X.rise u r (N*w) ω)^2) X.law ∧
      (∫ ω, (X.rise u r (N*w) ω)^2 ∂X.law) ≤ (2*(N:ℝ)+1)*D^2 := by
  let j := ⌊(N:ℝ)*w⌋
  let x (k : ℕ) := -j + ⌈(k:ℝ)*w⌉
  have hl : (j:ℝ) - ((-j:ℤ):ℝ) ≤ ((2*N:ℕ):ℝ)*w := by
    have hj : (j:ℝ) ≤ N*w := Int.floor_le _
    push_cast
    linarith only [hj]
  have hc (y : ℤ) (hy : |(y:ℝ)| ≤ N*w) :
      ∃ k ∈ Finset.range (2*N+1), ∃ z : ℤ, |(z:ℝ)| ≤ w ∧ y = z + x k := by
    have h₁ : -y ≤ j := Int.le_floor.mpr (by
      rw [Int.cast_neg]
      exact (neg_le_abs _).trans hy)
    have h₂ : y ≤ j := Int.le_floor.mpr (le_trans (le_abs_self _) hy)
    exact rise_cover hw hl (show y ∈ Icc (-j) j from ⟨by omega,h₂⟩)
  have hp := mul_pos (Nat.cast_pos.mpr hN : 0 < (N:ℝ)) hw
  obtain ⟨hi',he'⟩ := rise_sq_cover h hp.le x hc hi
  refine ⟨hi',he'.trans ?_⟩
  push_cast
  exact mul_le_mul_of_nonneg_left he (by positivity)

end TetrominoDeposition.Ages.Diagram
