/-
Le Chen. Optimizing the two signed bounds at positive duration. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ScoreSupplyMGF

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages.ScoreSupply

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {p s t a u D z : ℝ}

/-- The duration is strictly positive, so the quadratic regime uses p itself. -/
lemma parameter (hd : 1 ≤ D) (hp : 0 < p) (hz : 0 ≤ z) :
    ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1/(2*D) ∧
      -β*z + D^2*β^2*p ≤ -(1/(4*D^2)) * min (z^2/p) z := by
  have hD : 0 < D := by linarith
  let x := min (z/p) 1
  have hx : 0 ≤ x := le_min (div_nonneg hz hp.le) zero_le_one
  have hxp : x*p ≤ z := (le_div_iff₀ hp).mp (min_le_left _ _)
  let β := x/(2*D^2)
  have hb : 0 ≤ β := by unfold β; positivity
  have hi : β ≤ 1/(2*D) := by
    unfold β
    have hx1 : x ≤ 1 := min_le_right _ _
    gcongr
    nlinarith
  refine ⟨β, hb, hi, ?_⟩
  have he : x*z = min (z^2/p) z := by
    unfold x
    rw [min_mul_of_nonneg _ _ hz, one_mul, div_mul_eq_mul_div, sq]
  have he' : -(1/(4*D^2)) * min (z^2/p) z = -β*z/2 := by
    rw [← he]
    unfold β
    ring
  have hh : 2*D^2*β*p ≤ z := by
    rw [show 2*D^2*β = x from mul_div_cancel₀ x (by positivity)]
    exact hxp
  rw [he']
  linarith [mul_le_mul_of_nonneg_left hh hb]

end TetrominoDeposition.Ages.ScoreSupply
