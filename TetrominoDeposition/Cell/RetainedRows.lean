/-
Le Chen. Restricting the covariance to the retained strips. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.RetainedStripsTarget
public import TetrominoDeposition.Cell.StripSquaresClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {μ : Measure Catalogue} [IsProbabilityMeasure μ]
  {V G Y : Catalogue → ℝ} {B : ℝ} {S A C : Set ℤ} {i : ℤ} {W K : ℕ}

lemma retained_subset (W K : ℕ) :
    retainedRows W K ⊆ throughStrip W K := fun _ hz => hz.2

lemma retained_left (W K : ℕ) :
    retainedRows W K ∩ throughStrip W (-(K:ℤ)-1) = ∅ := by
  rw [through_left]
  exact Set.eq_empty_of_forall_notMem fun _ hz => hz.2.not_ge hz.1.1

lemma retained_omits (W : ℕ) (h : i ∉ shifts K) :
    retainedRows W K ⊆ (inStrip W i)ᶜ := by
  simp only [shifts,Finset.mem_Icc] at h
  rcases lt_or_ge i (-(K:ℤ)) with hl|hl
  · intro z hz hi
    have hu := through_mono W (show i ≤ -(K:ℤ)-1 by omega)
      (show z ∈ throughStrip W i from hi.2)
    rw [through_left,mem_Iio] at hu
    exact hu.not_ge hz.1
  exact (retained_subset W K).trans (earlier_rows W (by omega))

lemma retained_count (R m : ℕ) (hr : 1 ≤ R) (hm : m ≤ R^2) :
    m * (shifts (R^10)).card ≤ 3*R^12 := by
  have hc : (shifts (R^10)).card = 2*R^10 + 1 := by
    exact_mod_cast strips_card (R^10)
  have ht : 1 ≤ R^10 := Nat.one_le_pow _ R hr
  rw [hc]
  exact (Nat.mul_le_mul hm (show 2*R^10 + 1 ≤ 3*R^10 by omega)).trans_eq (by ring)

end Chord

end TetrominoDeposition.Cell
