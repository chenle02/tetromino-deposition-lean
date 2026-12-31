/-
Le Chen. One integrable envelope for all starting sites and passage values. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ScoreSupplyRoute

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages.ScoreSupply

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {p s t a u D z : ℝ}

def excursion (X : Diagram Ω) (p z : ℝ) : Set Ω :=
  {ω | ∃ (x : ℤ) (q : ℝ), X.HasScore 0 p 0 x 0 ω q ∧ (z < |(x : ℝ)| ∨ z < |q|)}

def rate (α : unitInterval) := 3 * Real.exp 5 / (α:ℝ)

lemma envelope (X : Diagram Ω) (hp : 0 ≤ p) :
    ∃ M : Ω → ℝ, Integrable M X.law ∧
      (∫ ω, M ω ∂X.law) ≤ Real.exp (rate X.α * p) ∧
      ∀ᵐ ω ∂X.law, 0 ≤ M ω ∧
        ∀ z : ℝ, ω ∈ excursion X p z → Real.exp (z - |X.drift| * p) ≤ M ω := by
  obtain ⟨M, hi, he, hm⟩ := (pathCounts X.α X.pos Ω X.law X.N X.B X.clocks
    0 (X.physical p) bot_le 0).2.2 0 1 le_rfl zero_le_one
  refine ⟨M, hi, he.trans_eq ?_, ?_⟩
  · rw [NNReal.coe_zero, sub_zero, clock X hp, Diagram.d, Real.sq_sqrt X.pos.le]
    unfold rate
    congr 1
    norm_num
    ring
  · filter_upwards [search_event X.clocks.1, hm] with ω hw h
    specialize h 0 (by simp)
    constructor
    · simpa using h ∅ (by simp)
    · rintro z ⟨x,q,hq,hz⟩
      obtain ⟨w,hw',hle⟩ := large_route hw.1 hp hq hz
      exact hle.trans (by simpa using h {w} (by simpa using hw'))

end TetrominoDeposition.Ages.ScoreSupply
