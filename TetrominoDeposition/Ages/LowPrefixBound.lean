/-
Le Chen. Covering all prefix destinations by shifted boxes. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.LowPrefix
public import TetrominoDeposition.Ages.CrossBudgetSum
public import TetrominoDeposition.Ages.RealPartition
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Ages.Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {a s u r l ξ B A d : ℝ}

/-- The box containing x gives a lower bound on the penalty in prefixHigh. -/
lemma prefix_box_cost {x j : ℤ} (hl : 0 < l) (hB : 0 < B)
    (hx : x ∈ shiftBox {0} (B/l) d j) (A : ℝ) :
    (1/4) * (A-1/2 + |(j:ℝ)| / 2) * B ≤ A*B/4 + l/8 * |(x:ℝ)-d| := by
  have hf : ∀ i ∈ ({0} : Finset ℤ), ∀ k ∈ ({0} : Finset ℤ), (i:ℝ)-k ≤ B/l := by
    simpa using (div_pos hB hl).le
  have hp := mul_le_mul_of_nonneg_right (shiftBox_penalty hf hx (Finset.mem_singleton_self 0))
    hl.le
  rw [mul_assoc, div_mul_cancel₀ _ hl.ne', Int.cast_zero, sub_zero] at hp
  linarith only [hp]

lemma prefixHigh_cover (hk : X.KernelInput) (hl : 0 < l) (hB : 0 < B) (hs : 0 ≤ s)
    (a u ξ A d : ℝ) : ∀ᵐ ω ∂X.law, ω ∈ X.prefixHigh a s u l B A d →
      ∃ j : ℤ, ω ∈ X.boxEvent (a+s) u l ξ B ((1/4) * (A-1/2 + |(j:ℝ)| / 2)) s
        (shiftBox {0} (B/l) d j) := by
  filter_upwards [hk.1] with ω hω
  rintro ⟨x, hx⟩
  obtain ⟨j, hj⟩ := shiftBox_cover {0} (div_pos hB hl) d x
  obtain ⟨i, hi⟩ := score_winner hω.1 hω.2 a s u x
  refine ⟨j, s, ⟨hs, le_rfl⟩, x, hj, i, X.score a s u x ω, ?_, ?_⟩
  · rwa [add_sub_cancel_right]
  · exact ((prefix_box_cost hl hB hj A).trans_lt hx).trans_le
      (le_add_of_nonneg_right (mul_nonneg (half_pos hl).le (abs_nonneg _)))

/-- The estimate is uniform in the location d and in the prefix duration. -/
lemma prefixHigh_bound (hk : X.KernelInput) (hl : 0 < l) (hB : 0 < B)
    (ht : X.BoxTail u r l ξ B) (ha : 0 ≤ a) (hs : s ∈ Icc 0 r) (A d : ℝ) :
    X.law.real (X.prefixHigh a s u l B A d) ≤
      Real.exp 6 * Real.exp (-((1/4)*A)) * Real.exp ((1/4)*(1/2)) * crossSum (1/4) := by
  let E (j : ℤ) := X.boxEvent (a+s) u l ξ B ((1/4) * (A-1/2 + |(j:ℝ)| / 2)) s
    (shiftBox {0} (B/l) d j)
  have he (j : ℤ) : X.law.real (E j) ≤ Real.exp 6 *
      Real.exp (-((1/4) * (A-1/2 + |(j:ℝ)| / 2))) :=
    ht (a+s) s hs (le_add_of_nonneg_left ha) _ _ (shiftBox_diameter {0} (B/l) d j)
  obtain ⟨hts, hsum⟩ := cross_series_rate (k := 1/4) (a := 1/2) (z := A)
    (S := fun j => X.law.real (E j)) (by norm_num) (Real.exp_pos 6).le le_rfl
    (fun _ => measureReal_nonneg) he
  exact (real_cover (A := E) (prefixHigh_cover hk hl hB hs.1 a u ξ A d)
    (fun _ => le_rfl) hts.hasSum).trans hsum

end TetrominoDeposition.Ages.Diagram
