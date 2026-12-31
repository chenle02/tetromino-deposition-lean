/-
Le Chen. Reward bins and the cost of a signed box change. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ChainPiece
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ages.Diagram

/-- Round a positive reward up and subtract one. The zero bin absorbs
all nonpositive rewards and the right endpoint B. -/
lemma chain_reward_bin {B : ℝ} (hB : 0 < B) (q : ℝ) :
    ∃ n : ℕ, (n = 0 ∨ (n : ℝ)*B < q) ∧ q ≤ ((n : ℝ)+1)*B := by
  let n := ⌈q/B⌉₊ - 1
  refine ⟨n,?_,?_⟩
  · by_cases hn : n = 0
    · exact .inl hn
    · have hlt : n < ⌈q/B⌉₊ := by unfold n at *; omega
      exact .inr ((lt_div_iff₀ hB).mp (Nat.lt_ceil.mp hlt))
  · have hle : ⌈q/B⌉₊ ≤ n+1 := by unfold n; omega
    exact (div_le_iff₀ hB).mp ((Nat.le_ceil _).trans (by exact_mod_cast hle))

/-- A quarter of the penalty covers the tilt. A further quarter pays
for the signed box change, up to the width of the original box. -/
lemma chain_split_cost {a r u w v l ξ B q A z : ℝ} {n : ℕ} {x y j : ℤ} {F : Finset ℤ}
    (hl : 0 < l) (hB : 0 < B) (hw : |w-u| ≤ l/4)
    (hF : ∀ i ∈ F, ∀ j ∈ F, (i : ℝ)-j ≤ B/l) (hy : y ∈ F)
    (hx : x ∈ shiftBox F (B/l) (ξ*r) j)
    (hb : q + (u-w)*((x : ℝ)-y) - r*v + l/2*|(x : ℝ)-y-ξ*r| ≤ ((n : ℝ)+1)*B)
    (hz : z*B < A + q - (a+r)*(v+(w-u)*ξ)) :
    (z-(n : ℝ)-2+|(j : ℝ)|/4)*B < A - a*(v+(w-u)*ξ) := by
  have hp := mul_le_mul_of_nonneg_right (shiftBox_penalty hF hx hy) hl.le
  rw [mul_assoc,div_mul_cancel₀ _ hl.ne'] at hp
  have ht : (w-u)*((x : ℝ)-y-ξ*r) ≤ l/4*|(x : ℝ)-y-ξ*r| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hw (abs_nonneg _)
  linarith only [hp,ht,hb,hz,hB]

end TetrominoDeposition.Ages.Diagram
