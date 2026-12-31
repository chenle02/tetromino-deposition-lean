/-
Le Chen. Price increments at the two terminal sites. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.WinnerTailPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {u D l t L C δ : ℝ} {j : ℤ}

lemma price_pair (h : LineInput.{v}) (hk : X.KernelInput) (r : ℝ) (hu : 0 < l)
    (hD : 0 < D) (hL : 1 ≤ L) (ht : 1 ≤ t) (hC : 0 < C)
    (hc : L*(6*(4*t)+3) ≤ C*δ) (hw : 1 ≤ D/l) (hj : j = ⌈(4*(4*t)+2)*(D/l)⌉)
    (u : ℝ) :
    0 < j ∧ X.law.real {ω | C*D < X.price u r (u+L*l) j ω} ≤ δ ∧
      X.law.real {ω | C*D < X.price u r (u-L*l) (-j) ω} ≤ δ := by
  have h₁ : (4*(4*t)+2)*(D/l) ≤ (j:ℝ) := by rw [hj]; exact Int.le_ceil _
  have h₂ : (j:ℝ) < (4*(4*t)+2)*(D/l)+1 := by rw [hj]; exact Int.ceil_lt_add_one _
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have hL' := zero_lt_one.trans_le hL
  have hj' : (0:ℝ) < j := (by positivity : 0 < (4*(4*t)+2)*(D/l)).trans_le h₁
  have h₃ : (j:ℝ) ≤ (6*(4*t)+3)*(D/l) := by
    linarith only [h₂,hw,mul_pos ht' (div_pos hD hu)]
  have h₄ := (le_div_iff₀ hu).mp (show (j:ℝ) ≤ (6*(4*t)+3)*D/l by rwa [mul_div_assoc])
  have h₅ : L*l*(j:ℝ) ≤ C*D*δ := by
    linarith only [mul_le_mul_of_nonneg_left h₄ hL'.le,mul_le_mul_of_nonneg_right hc hD.le]
  have hp : (u+L*l-u)*(j:ℝ) = L*l*(j:ℝ) := by ring
  have hm : (u-L*l-u)*((-j:ℤ):ℝ) = L*l*(j:ℝ) := by rw [Int.cast_neg]; ring
  have hpos := (mul_pos (mul_pos hL' hu) hj').le
  refine ⟨by exact_mod_cast hj',price_tail h hk r ?_ hC hD ?_,price_tail h hk r ?_ hC hD ?_⟩
  · exact hpos.trans_eq hp.symm
  · exact hp.trans_le h₅
  · exact hpos.trans_eq hm.symm
  · exact hm.trans_le h₅

end Diagram

end TetrominoDeposition.Ages
