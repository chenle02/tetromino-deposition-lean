/-
Le Chen. Passage witnesses and the single route exponential bound. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ScoreSupplyMGF
public import TetrominoDeposition.Cell.CountPathClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages.ScoreSupply

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {p s t a u D z : ℝ}

lemma large_route {ω : Ω} {x : ℤ} {q : ℝ} (hn : good (X.N ω)) (hp : 0 ≤ p)
    (hq : X.HasScore 0 p 0 x 0 ω q) (hz : z < |(x : ℝ)| ∨ z < |q|) :
    ∃ w ∈ routes (X.N ω) (marks (X.B ω)) 0 (X.physical p) 0,
      Real.exp (z - |X.drift| * p) ≤ pathMass 0 0 1 w := by
  obtain ⟨k,hk,rfl⟩ := hq
  rw [window] at hk
  obtain ⟨cs,hcs⟩ := ((passage_coe hn (show (0 : Time) ≤ X.physical p from bot_le)).mp hk).1
  refine ⟨(cs,x,k),hcs,?_⟩
  simp only [pathMass, zero_mul, add_zero, one_mul, Real.exp_le_exp] at hz ⊢
  have hab := mul_nonneg (abs_nonneg X.drift) hp
  rcases hz with hz | hz
  · have hx : |(x:ℝ)| ≤ cs.length := by
      have h := (cell_size hcs).1
      rw [sub_zero] at h
      exact_mod_cast h
    linarith [abs_nonneg (k:ℝ)]
  · have h := abs_sub (X.d * k) (X.drift * p)
    rw [abs_mul, abs_mul, abs_of_pos X.d_pos, abs_of_nonneg hp] at h
    have hb := mul_le_of_le_one_left (abs_nonneg (k:ℝ)) (scale_le_one X)
    linarith [Nat.cast_nonneg (α := ℝ) cs.length]

end TetrominoDeposition.Ages.ScoreSupply
