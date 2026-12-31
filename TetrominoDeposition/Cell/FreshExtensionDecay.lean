/-
Le Chen. The gain comparison on a fresh extension. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.FreshExtensionTarget
public import TetrominoDeposition.Cell.ExtensionGridClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace FreshExtension

variable {q ε k X : ℝ}

def start : ℝ := 1026000^4

lemma start_large : 4001 ≤ start := by norm_num [start]

lemma decay (hx : 1 ≤ X) (he : ε ≤ 1/2) (hq : 8000 ≤ q)
    (hk : start ≤ k) (hx' : k ≤ X^((3:ℝ)/1000)) :
    4000*(1026000*k^(-1+ε))^q + X^(-10*q) ≤ k^(-1000:ℝ) := by
  have hk' := start_large.trans hk
  have h₁ : 1 ≤ k := by linarith
  have hp := zero_lt_one.trans_le h₁
  have hh : 1026000 ≤ k^((1:ℝ)/4) := by
    refine le_trans (b:=start^((1:ℝ)/4)) ?_
      (Real.rpow_le_rpow (by norm_num [start]) hk (by norm_num))
    rw [start,← Real.rpow_natCast_mul (by norm_num)]
    norm_num
  have hb : (1026000*k^(-1+ε))^q ≤ k^(-2000:ℝ) := by
    have hs : 1026000*k^(-1+ε) ≤ k^(-(1:ℝ)/4) := by
      refine (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ k^(-1+ε))).trans ?_
      rw [← Real.rpow_add hp]
      exact Real.rpow_le_rpow_of_exponent_le h₁ (by linarith)
    refine (Real.rpow_le_rpow (by positivity) hs (by linarith : 0 ≤ q)).trans ?_
    rw [← Real.rpow_mul hp.le]
    exact Real.rpow_le_rpow_of_exponent_le h₁ (by linarith)
  have hl : X^(-10*q) ≤ k^(-2000:ℝ) := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_nonpos hp hx' (by norm_num : (-2000:ℝ) ≤ 0))
    rw [← Real.rpow_mul (zero_le_one.trans hx)]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  calc
    _ ≤ 4001*k^(-2000:ℝ) := by linarith only [hb,hl]
    _ ≤ k^((1:ℝ))*k^(-2000:ℝ) := by rw [Real.rpow_one]; gcongr
    _ ≤ _ := by rw [← Real.rpow_add hp]; exact Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num)

end FreshExtension

end TetrominoDeposition.Cell
