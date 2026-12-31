/-
Le Chen. The first absolute deviation at durations at least one. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ScoreSupplyTail
public import TetrominoDeposition.Ages.ScoreSupplyFluct

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages.ScoreSupply

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {p s t a u D z : ℝ}

lemma long_fluct (X : Diagram Ω) (hu : |u / X.d| ≤ D) (hp : 1 ≤ p) :
    X.fluct p u ≤ 4 * gainBound X.α D * Real.exp 1 * Real.sqrt p := by
  let K := gainBound X.α D
  have hk : 0 < K := zero_lt_one.trans_le (gainBound_ge X.α ((abs_nonneg _).trans hu))
  have hs : 1 ≤ Real.sqrt p := Real.one_le_sqrt.mpr hp
  have hp0 := zero_lt_one.trans_le hp
  let β := 1 / (2*K*Real.sqrt p)
  have hb : 0 < β := by unfold β; positivity
  have hi : β ≤ 1/(2*K) :=
    one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_right (by positivity) hs)
  obtain ⟨hm, he, hdom⟩ := both_signs X hu hp0.le hb.le hi
  have hexp : K^2 * β^2 * p ≤ 1 := by
    unfold β
    rw [div_pow, mul_pow, Real.sq_sqrt hp0.le]
    field_simp
    nlinarith
  have hfi := ((score_int X p u).sub (integrable_const (X.mean p u))).abs
  apply le_of_mul_le_mul_left _ hb
  rw [Diagram.fluct, ← integral_const_mul]
  refine (integral_mono (hfi.const_mul β) hm ?_).trans (he.trans ?_)
  · intro ω
    refine le_trans ?_ (hdom ω)
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  · refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num :
      (0:ℝ) ≤ 2)).trans_eq ?_
    change 2 * Real.exp 1 = β * (4 * K * Real.exp 1 * Real.sqrt p)
    unfold β
    field_simp
    norm_num

end TetrominoDeposition.Ages.ScoreSupply
