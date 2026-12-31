/-
Le Chen. Centred exponential moments and tails at a fixed sticky fraction. Book, Chapters 4
and 14. Time and tilt are physical throughout.
-/
module

public import TetrominoDeposition.Cell.DescendSupport

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {α : unitInterval} {u : ℝ}
  {A : Finset ℤ} {F : Profile ℝ → ℝ}
  {d : (Profile ℝ → ℝ) → ℝ → ℝ} {b : (Profile ℝ → ℝ) → ℝ}
  {s t T ε : ℝ} {n : ℕ}

lemma ReadComparison.window (h : ReadComparison α u d b)
    (hs : 0 ≤ s) (hst : s ≤ t) (hw : (t-s)*supportRate ≤ 1)
    (hi : ∀ {A F}, LocalRead A F → d F s ≤ 0)
    (hf : LocalRead A F) : d F t ≤ 0 := by
  let n := (A.card:ℝ)+1
  have hp := fence_pos zero_lt_one (show 0 < n by unfold n; positivity) (b F) s t
  refine le_of_forall_pos_le_add fun ε he => ?_
  have hb := h.bound (div_pos he hp) hs hw hi A.card hf (by omega) t ⟨hst,le_rfl⟩
  refine hb.trans (le_of_eq ?_)
  rw [zero_add]
  change fence (ε / fence 1 (b F) n s t) (b F) n s t = ε
  rw [show ∀ k, fence k (b F) n s t = k * fence 1 (b F) n s t by
    intro k; unfold fence; ring]
  exact div_mul_cancel₀ _ hp.ne'

lemma ReadComparison.nonpos (h : ReadComparison α u d b)
    (hf : LocalRead A F) (ht : 0 ≤ t) : d F t ≤ 0 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (t * supportRate)
  have hr := supportRate_pos
  suffices ∀ n : ℕ, ∀ t : ℝ, 0 ≤ t → t * supportRate ≤ n →
      ∀ {A F}, LocalRead A F → d F t ≤ 0 from this n t ht hn.le hf
  intro m
  induction m with
  | zero =>
    intro x hx hle A F hf
    rw [Nat.cast_zero] at hle
    have he : x = 0 := le_antisymm (nonpos_of_mul_nonpos_left hle hr) hx
    rw [he]
    exact h.initial hf
  | succ m ih =>
    intro x hx hle A F hf
    rw [Nat.cast_succ] at hle
    by_cases he : x * supportRate ≤ m
    · exact ih x hx he hf
    have h₀ : 0 ≤ (m:ℝ)/supportRate := by positivity
    have h₁ := (div_le_iff₀ hr).mpr (le_of_not_ge he)
    have heq := div_mul_cancel₀ (m:ℝ) hr.ne'
    exact h.window h₀ h₁ (by rw [sub_mul,heq]; linarith)
      (fun hg => ih _ h₀ heq.le hg) hf

end TetrominoDeposition.Cell
