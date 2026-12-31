/-
Le Chen. The total displacement of a high-scoring winner after summing the penalties. Book,
Chapter 14.
-/
module

public import TetrominoDeposition.Ages.FractionDecay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ages.Diagram.GapRow

lemma too_few_sum {C ζ ε β δ c W H B t v : ℝ} {k : ℕ} {x : ℕ → ℤ} {q : ℕ → ℝ}
    (he : 0 < ε) (hc : ε ≤ c/4) (hd : ε ≤ β*δ/2)
    (hb : 0 < β) (hH : 0 < H) (hB : 0 < B) (hw : W*H = B)
    (hk : 1 ≤ k) (hK : C/ε ≤ (k:ℝ)^ζ)
    (hs : (k:ℝ)*t*v-C*(k:ℝ)^(1-ζ)*B ≤ ∑ j ∈ Finset.range k, q j)
    (hp : ∀ j < k, q j ≤ t*v+ε*B-β*H*|(x (j+1):ℝ)-x j|) :
    (∑ j ∈ Finset.range k, |(x (j+1):ℝ)-x j|) ≤ δ*k*W ∧
      (k:ℝ)*(t*v-c/4*B) ≤ ∑ j ∈ Finset.range k, q j := by
  have hk₀ : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have hl : C*(k:ℝ)^(1-ζ) ≤ k*ε := by
    rw [Real.rpow_sub hk₀,Real.rpow_one,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ he).mp hK) hk₀.le]
  have hs' : (k:ℝ)*(t*v-ε*B) ≤ ∑ j ∈ Finset.range k, q j := by
    linarith only [hs,mul_le_mul_of_nonneg_right hl hB.le]
  refine ⟨?_,le_trans (mul_le_mul_of_nonneg_left
    (sub_le_sub le_rfl (mul_le_mul_of_nonneg_right hc hB.le)) hk₀.le) hs'⟩
  have hu := Finset.sum_le_sum (s := Finset.range k) (fun j hj => hp j (Finset.mem_range.mp hj))
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    ← Finset.mul_sum] at hu
  apply le_of_mul_le_mul_left _ (mul_pos hb hH)
  calc
    _ ≤ 2*ε*k*B := by linarith only [hs',hu]
    _ ≤ β*δ*k*B := by linarith only [mul_le_mul_of_nonneg_right hd (mul_pos hk₀ hB).le]
    _ = β*H*(δ*k*W) := by rw [← hw]; ring

end TetrominoDeposition.Ages.Diagram.GapRow
