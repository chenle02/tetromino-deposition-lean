/-
Le Chen. Expected visits and hits under the parent flags. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripHitsMeans

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Cell

open Chord

namespace StripHits

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {p n K : ℕ} {U : Set Ω} {F : Fin p → Set Ω} {E : Fin p → Fin n → ℤ → Set Ω}

lemma visit_bound {A C π : ℝ} (hA : 1 ≤ A) (hC : 1 ≤ C)
    (hu : NullMeasurableSet U P) (hp : P.real U ≤ C*π)
    (hf : ∀ a, NullMeasurableSet (F a) P)
    (he : ∀ a i, ∀ k ∈ shifts K, NullMeasurableSet (E a i k) P)
    (hg : ∀ᵐ ω ∂P, ω ∈ U → ∃ ℓ : Fin p → Fin n → ℕ,
      (∑ a, ∑ i, (ℓ a i:ℝ)) ≤ C*A*p*n ∧
      ∀ a i, {k | ω ∈ E a i k}.Finite ∧ {k | ω ∈ E a i k}.ncard ≤ ℓ a i) :
    (∑ a, ∑ i, ∑ k ∈ shifts K, P.real (U ∩ F a ∩ E a i k)) ≤ C^2*π*A*p*n := by
  have hsum := Means.sum Finset.univ fun a _ => Means.sum Finset.univ fun i _ =>
    Means.sum (shifts K) fun k hk => Means.event ((hu.inter (hf a)).inter (he a i k hk))
  have hpc : 0 ≤ C*A*p*n := by
    have : 0 ≤ C := by linarith
    have : 0 ≤ A := by linarith
    positivity
  refine le_trans (hsum.bound ((Means.event hu).scale (C*A*p*n)) ?_) ?_
  · filter_upwards [hg] with ω h
    by_cases hw : ω ∈ U
    · obtain ⟨ℓ,ha,hv⟩ := h hw
      rw [tick, indicator_of_mem hw,mul_one]
      exact (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun i _ =>
        visits (U := U) (F := F a) K (hv a i)).trans ha
    · rw [tick, indicator_of_notMem hw,mul_zero]
      exact le_of_eq (Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun i _ =>
        zero_beyond (E a i) (shifts K) (show ω ∉ U ∩ F a from fun h' => hw h'.1))
  · exact (mul_le_mul_of_nonneg_left hp hpc).trans_eq (by ring)

end StripHits

end TetrominoDeposition.Cell
