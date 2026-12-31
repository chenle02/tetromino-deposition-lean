module

public import TetrominoDeposition.Cell.LawTarget
public import Mathlib.Data.Finset.Sort

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

/-- Every finite set of observations belongs to an increasing schedule
starting at zero. Beyond the list we repeat an upper bound. -/
lemma schedule (s : Finset Time) :
    ∃ t : ℕ → Time, t 0 = 0 ∧ Monotone t ∧ ∀ i : s, ∃ n, t n = i := by
  let f := s.orderEmbOfFin rfl
  let g := fun k : ℕ => if h : k < s.card then f ⟨k,h⟩ else s.sup id
  have hg : Monotone g := by
    intro i j hij
    unfold g
    split
    · rename_i hi
      split
      · exact f.monotone hij
      · exact Finset.le_sup (f := id) (s.orderEmbOfFin_mem rfl _)
    · rename_i hi
      rw [dite_eq_right (not_lt.mpr ((not_lt.mp hi).trans hij))]
  let t : ℕ → Time := fun k => if k = 0 then 0 else g (k-1)
  refine ⟨t, by simp [t], ?_, ?_⟩
  · intro i j hij
    unfold t
    split
    · exact bot_le
    · rename_i hi
      rw [ite_eq_right (by omega : j ≠ 0)]
      exact hg (Nat.sub_le_sub_right hij _)
  · intro i
    obtain ⟨k, hk⟩ : ∃ k, f k = i.val := by
      change i.val ∈ range f
      rw [show range f = ↑s from s.range_orderEmbOfFin rfl]
      exact i.property
    exact ⟨k.val + 1, by simpa [t, g, k.isLt] using hk⟩

def increments (t : ℕ → Time) (x : Time → ℕ) (k : ℕ) :=
  x (t (k+1)) - x (t k)

def reconstruct (d : ℕ → ℕ) (k : ℕ) := ∑ i ∈ Finset.range k, d i

lemma reconstruct_eq {t : ℕ → Time} (h₀ : t 0 = 0) (ht : Monotone t)
    {x : Time → ℕ} (hx : x 0 = 0) (hm : Monotone x) (k : ℕ) :
    reconstruct (increments t x) k = x (t k) := by
  induction k with
  | zero => simp [reconstruct, h₀, hx]
  | succ k h =>
    unfold reconstruct at h ⊢
    rw [Finset.sum_range_succ, h]
    exact Nat.add_sub_of_le (hm (ht (Nat.le_succ k)))

end TetrominoDeposition.Cell
