/-
Le Chen. Expected visits and hits under the parent flags. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripHitsCharge

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Cell

open Chord

namespace StripHits

variable {Ω : Type*} {p n : ℕ}

lemma common {A C : ℝ} (hA : 1 ≤ A) (hC : 1 ≤ C)
    {U : Set Ω} (F : Fin p → Set Ω) (K : ℕ)
    {E : Fin p → Fin n → ℤ → Set Ω} (M : Fin p → Fin n → ℤ → Set Ω)
    {ω : Ω} (hg : ω ∈ U → ∃ ℓ : Fin p → Fin n → ℕ,
      (∑ a, ∑ i, (ℓ a i:ℝ)) ≤ C*A*p*n ∧ ∀ a, fits (E a) ω (2 * ∑ i, ℓ a i)) :
    let L := ⌊2*(n:ℝ)*A^100⌋₊
    (∑ a, hits U (F a) K (E a) (M a) ω) ≤
      C*p*n*A^(-(65:ℝ)) * tick U ω + ∑ a, flagged (F a) (M a) K L ω := by
  intro L
  by_cases hw : ω ∈ U
  · obtain ⟨ℓ, ht, hf⟩ := hg hw
    rw [tick, indicator_of_mem hw, mul_one]
    exact charge U F K M hA hC ht hf
  · rw [tick, indicator_of_notMem hw, mul_zero, zero_add]
    refine Finset.sum_le_sum fun a _ => ?_
    have h : ω ∉ U ∩ F a := fun h' => hw h'.1
    exact (zero_beyond (fun i => stripHit K (E a i) (M a i)) Finset.univ h).le.trans
      (flagged_nonneg _ _ _ _ _)

end StripHits

end TetrominoDeposition.Cell
