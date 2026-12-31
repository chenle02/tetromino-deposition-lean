/-
Le Chen. Cost of retained strip visits on the common event. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripCostVisit

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Cell

open Chord StripHits

namespace StripCost

variable {Ω : Type*} {A S : ℝ} {n K : ℕ} {U F : Set Ω}
  {E : ℤ → Set Ω} {D : Fin n → ℤ → Ω → ℝ} {i : Fin n}

lemma energy {H F : Set Ω} (h : H ⊆ F) (A B : ℝ) (e : Ω → ℝ) (ω : Ω) :
    A^32*B^2*tick H ω * e ω ≤
      A^64*B^4*tick H ω + F.indicator (fun w => e w ^ 2) ω := by
  by_cases hw : ω ∈ H
  · simp only [tick,indicator_of_mem hw,indicator_of_mem (h hw),mul_one]
    apply (young _ _).trans_eq
    ring
  · simp only [tick,indicator_of_notMem hw,mul_zero,zero_mul,zero_add]
    exact indicator_nonneg (fun _ _ => sq_nonneg _) _

lemma child (ha : 1 ≤ A) (hs : 0 < S) (K : ℕ) (E : ℤ → Set Ω)
    (D : Fin n → ℤ → Ω → ℝ) (i : Fin n) (U F : Set Ω) (ω : Ω) (hw : ω ∈ U) :
    let B := A^2*S
    let H := U ∩ F ∩ stripHit K E (stripMark D A S i)
    let e := fun w => ∑ k ∈ shifts K, D i k w ^ 2
    A^16*B^3 * (∑ k ∈ shifts K, cost (E k) F (D i k) ω) ≤
      B^4 * (∑ k ∈ shifts K, tick (U ∩ F ∩ E k) ω) +
        A^64*B^4*tick H ω + F.indicator (fun w => e w ^ 2) ω := by
  intro B H e
  have h := Finset.sum_le_sum (s := shifts K)
    fun _ hk => visit ha hs E D i U F ω hw hk
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at h
  rw [add_assoc]
  exact h.trans (add_le_add le_rfl (energy (H := H) (fun _ hz => hz.1.2) A B e ω))

end StripCost

end TetrominoDeposition.Cell
