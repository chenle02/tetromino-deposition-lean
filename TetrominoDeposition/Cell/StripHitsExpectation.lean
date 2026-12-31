/-
Le Chen. Expected visits and hits under the parent flags. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripHitsMeans
public import TetrominoDeposition.Cell.StripHitsCommon

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Cell

open Chord

namespace StripHits

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {p n K : ℕ} {U : Set Ω} {F : Fin p → Set Ω} {E M : Fin p → Fin n → ℤ → Set Ω}

lemma hit_bound {A C π : ℝ} (hA : 1 ≤ A) (hC : 1 ≤ C)
    (hu : NullMeasurableSet U P) (hp : P.real U ≤ C*π)
    (hh : ∀ a i, NullMeasurableSet (U ∩ F a ∩ stripHit K (E a i) (M a i)) P)
    (hg : ∀ᵐ ω ∂P, ω ∈ U → ∃ ℓ : Fin p → Fin n → ℕ,
      (∑ a, ∑ i, (ℓ a i:ℝ)) ≤ C*A*p*n ∧ ∀ a, fits (E a) ω (2 * ∑ i, ℓ a i)) :
    let L := ⌊2*(n:ℝ)*A^100⌋₊
    let Y := fun a => flagged (F a) (M a) K L
    (∀ a, Integrable (Y a) P ∧ (∫ ω, Y a ω ∂P) ≤ 2*C*π*n*A^(-(65:ℝ))) →
    (∑ a, ∑ i, P.real (U ∩ F a ∩ stripHit K (E a i) (M a i))) ≤
      (C^2+2*C)*π*p*n*A^(-(65:ℝ)) := by
  intro L Y hy
  have hsum := Means.sum Finset.univ fun a _ =>
    Means.sum Finset.univ fun i _ => Means.event (hh a i)
  have hi (a) : Means P (Y a) (∫ ω, Y a ω ∂P) := ⟨(hy a).1, rfl⟩
  have hm := Means.sum Finset.univ (fun a _ => hi a)
  have hb := ((Means.event hu).scale (C*p*n*A^(-(65:ℝ)))).add hm
  refine le_trans (hsum.bound hb ?_) ?_
  · filter_upwards [hg] with ω h
    exact common hA hC F K M h
  · have hc : 0 < C := by linarith
    have ha : 0 < A := by linarith
    have hle := Finset.sum_le_sum (s := Finset.univ) fun a _ => (hy a).2
    refine (add_le_add (mul_le_mul_of_nonneg_left hp (by positivity)) hle).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,nsmul_eq_mul]
    ring

end StripHits

end TetrominoDeposition.Cell
