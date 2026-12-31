/-
Le Chen. Cost of retained strip visits on the common event. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripCostWeights

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Cell

open Chord StripHits

namespace StripCost

variable {Ω : Type*} {A S : ℝ} {n K : ℕ} {U F : Set Ω}
  {E : ℤ → Set Ω} {D : Fin n → ℤ → Ω → ℝ} {i : Fin n}

def cost (E F : Set Ω) (D : Ω → ℝ) (ω : Ω) :=
  E.indicator (fun w => tick F w * |D w|) ω

lemma visit (ha : 1 ≤ A) (hs : 0 < S) (E : ℤ → Set Ω) (D : Fin n → ℤ → Ω → ℝ)
    (i : Fin n) (U F : Set Ω) (ω : Ω) (hw : ω ∈ U) {k : ℤ} (hk : k ∈ shifts K) :
    let B := A^2*S
    let H := U ∩ F ∩ stripHit K E (stripMark D A S i)
    A^16*B^3 * cost (E k) F (D i k) ω ≤
      B^4 * tick (U ∩ F ∩ E k) ω + A^32*B^2 * tick H ω * D i k ω ^ 2 := by
  intro B H
  have hn : 0 ≤ A^32*B^2 * tick H ω * D i k ω ^ 2 := by
    have : 0 ≤ tick H ω := indicator_nonneg (fun _ _ => zero_le_one) _
    positivity
  by_cases he : ω ∈ E k
  · by_cases hf : ω ∈ F
    · have hx : ω ∈ U ∩ F ∩ E k := ⟨⟨hw,hf⟩,he⟩
      simp only [cost,tick,indicator_of_mem he,indicator_of_mem hf,indicator_of_mem hx,
        one_mul,mul_one]
      by_cases hm : ω ∈ stripMark D A S i k
      · have hh : ω ∈ H := ⟨⟨hw,hf⟩,k,hk,he,hm⟩
        rw [indicator_of_mem hh, mul_one]
        exact marked _ _ _
      · exact (small ha hs (not_lt.mp hm)).trans (le_add_of_nonneg_right hn)
    · have hx : ω ∉ U ∩ F ∩ E k := fun h => hf h.1.2
      simpa only [cost,tick,indicator_of_mem he,indicator_of_notMem hf,indicator_of_notMem hx,
        zero_mul,mul_zero,zero_add] using hn
  · have hx : ω ∉ U ∩ F ∩ E k := fun h => he h.2
    simpa only [cost,tick,indicator_of_notMem he,indicator_of_notMem hx,mul_zero,zero_add]
      using hn

end StripCost

end TetrominoDeposition.Cell
