/-
Le Chen. The steering scale and the terminal allowance after a prefix stop. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.FlatTerminal
public import TetrominoDeposition.Ages.CommonScale
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {a c C u T t r p z γ M L θ cap H k K B P D ξ l R m A : ℝ} {n : ℕ}

variable {ν : Measure (Profile ℝ)} {ω : Ω} {i : ℤ} {q : ℝ}

variable {W b ζ τ Z V J U : ℝ} {x y : ℤ}

lemma prefix_parameters (hc : 0 < k) (_hK : 0 < K) (hb : 0 < b) :
    ∃ Z A : ℝ, 1 ≤ Z ∧ 3*K*Real.exp (-k*Z) ≤ 1/4 ∧ 1 ≤ A ∧
      1+4*Z*K ≤ b*A^((1:ℝ)/8) := by
  let Z := max 1 (12*K/k)
  have hz : 12*K ≤ k*Z := (div_le_iff₀' hc).mp (le_max_right _ _)
  obtain ⟨A,hA,hA'⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).eventually
      (eventually_ge_atTop ((1+4*Z*K)/b)))).exists
  refine ⟨Z,A,le_max_left _ _,?_,hA,(div_le_iff₀' hb).mp hA'⟩
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  linarith only [hz,Real.add_one_le_exp (k*Z)]

lemma prefix_width (hB : 0 < B) (hh : 0 < H) (hl : H ≤ l) (hd : D ≤ K*B)
    (hK : 0 < K) (hZ : 1 ≤ Z) (hA : 1+4*Z*K ≤ b*A^((1:ℝ)/8))
    (hw : b*A^((1:ℝ)/8) ≤ V/(B/H)) :
    B/H+4*Z*D/l ≤ V := by
  have hz := zero_lt_one.trans_le hZ
  have hp := hh.trans_le hl
  have h₁ := (le_div_iff₀ (div_pos hB hh)).mp (hA.trans hw)
  have hD : 4*Z*D ≤ 4*Z*(K*B) := mul_le_mul_of_nonneg_left hd (by positivity)
  refine le_trans ?_ h₁
  rw [add_mul,one_mul]
  refine add_le_add le_rfl ((div_le_div_of_nonneg_right hD hp.le).trans ?_)
  exact (div_le_div_of_nonneg_left (by positivity) hh hl).trans_eq (by ring)

lemma flat_ratio_upper (hf : X.FlatRatios cap ζ A b K) (hz : 0 < ζ)
    (hK : 0 < K) (hB : 0 < X.envelope 0 (1/8) t) (ht : 1 ≤ t) (htT : t ≤ T) :
    X.envelope 0 (1/8) T ≤ K*(T/t)*X.envelope 0 (1/8) t := by
  have hh := (hf t ht T htT).2.1
  apply (div_le_iff₀ hB).mp
  have hp := (one_le_div (zero_lt_one.trans_le ht)).mpr htT
  have hpow : (T/t)^(1-ζ) ≤ T/t :=
    (Real.rpow_le_rpow_of_exponent_le hp (sub_le_self _ hz.le)).trans_eq (Real.rpow_one _)
  exact hh.trans (mul_le_mul_of_nonneg_left hpow hK.le)

end Diagram

end TetrominoDeposition.Ages
