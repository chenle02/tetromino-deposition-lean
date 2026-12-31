/-
Le Chen. Proof of `PenaltyBridge`: the interval penalty at the cut zero contains the
full-duration penalty from time zero. Book, Chapters 15 and 17.
-/
module

public import TetrominoDeposition.Ring.PenaltyBridge.Target

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Ring

open Graphical

/-- A strict violation of `bound` by a route on (0,l] from the output x is a
violation of the interval penalty at the cut zero, horizon l and centre z. -/
lemma fullPenalty_subset {Ω : Type*} (N : Ω → Counts) (M : Ω → Cell.Bits) (v : ℝ)
    (B : ℝ → ℝ) (l : Time) (z u : ℝ) :
    {ω | ∃ (x y q : ℤ) (cs : List ℤ), |(x : ℝ) - z| ≤ B l ^ 2 ∧
      Route (N ω) (Cell.marks (M ω)) 0 x (Ioc 0 l) cs y q ∧
      ¬ Box.bound v (1/(2*B l)) (u*B l) 0 l x y q} ⊆ Cell.intervalEvent N M v B l z u := by
  rintro ω ⟨x, y, q, cs, hx, hR, hb⟩
  refine ⟨0, zero_le, y, x, q, hx, ⟨cs, hR⟩, ?_⟩
  simp only [Box.bound, not_le, NNReal.coe_zero, sub_zero] at hb
  rw [abs_sub_comm]
  have e : 1 / (2 * B l) * |(x:ℝ) - y| = |(x:ℝ) - y| / (2 * B l) := by ring
  simp only [NNReal.coe_zero, sub_zero]
  nlinarith [mul_comm v (l:ℝ)]

/-- `PenaltyBridge`. -/
theorem penaltyBridge : PenaltyBridge.{u} := by
  intro Ω _ P _ N M v B t₀ A c h l hl z u hu
  exact (measureReal_mono (fullPenalty_subset N M v B l z u) (measure_ne_top _ _)).trans
    (h l hl z u hu)

end TetrominoDeposition.Ring
