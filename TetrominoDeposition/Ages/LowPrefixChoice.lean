/-
Le Chen. A common threshold for a low suffix and its preceding scores. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.LowPrefixBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ages.Diagram

universe v

lemma prefix_decay {M t : ℝ} (ht : 32*M ≤ t) : M * Real.exp (-t) ≤ 1/32 := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
  linarith only [ht, Real.add_one_le_exp t]

/-- The threshold is absolute, before choosing the law, the horizon or
the point about which the destination boxes are shifted. -/
lemma low_prefix_choice :
    ∃ A : ℝ, 128 ≤ A ∧ Real.exp 6 * Real.exp (-A) ≤ 1/32 ∧
      ∀ {Ω : Type v} [MeasurableSpace Ω] (X : Diagram Ω) {u r l ξ B : ℝ},
        X.KernelInput → 0 < l → 0 < B → X.BoxTail u r l ξ B →
        ∀ a : ℝ, 0 ≤ a → ∀ s ∈ Icc 0 r, ∀ d : ℝ,
          X.law.real (X.prefixHigh a s u l B A d) ≤ 1/32 := by
  let M := Real.exp 6 * Real.exp ((1/4)*(1/2)) * crossSum (1/4)
  let A := max 128 (max (32 * Real.exp 6) (128*M))
  have h₁ : 32 * Real.exp 6 ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : 128 * M ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨A, le_max_left _ _, prefix_decay h₁, ?_⟩
  intro Ω _ X u r l ξ B hk hl hB ht a ha s hs d
  apply (prefixHigh_bound hk hl hB ht ha hs A d).trans
  have h : M * Real.exp (-((1/4)*A)) ≤ 1/32 :=
    prefix_decay (by linarith only [h₂])
  apply le_trans _ h
  exact le_of_eq (by unfold M; ring)

end TetrominoDeposition.Ages.Diagram
