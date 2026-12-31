module

public import TetrominoDeposition.Cell.SplitEvent

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

/-- A block is the coordinatewise increment of the two cumulative counts. -/
lemma split_append (b : ℕ → Bool) (l n : ℕ) :
    splitCount b 0 (l+n) = splitCount b 0 l + splitCount b l n := by
  have h : hits b 0 (l+n) = hits b 0 l + hits b l n := by
    simp only [hits, Finset.card_filter, Finset.sum_range_add, zero_add]
  apply Prod.ext
  · exact h
  · have hl := hits_le b 0 l
    have hn := hits_le b l n
    change l+n - hits b 0 (l+n) = (l - hits b 0 l) + (n - hits b l n)
    omega

lemma split_sub (b : ℕ → Bool) {l r : ℕ} (h : l ≤ r) :
    splitCount b 0 r - splitCount b 0 l = splitCount b l (r-l) := by
  have e := split_append b l (r-l)
  rw [Nat.add_sub_of_le h] at e
  rw [e]
  exact Prod.ext (Nat.add_sub_cancel_left _ _) (Nat.add_sub_cancel_left _ _)

variable {m : ℕ}

def partialCount (n : Fin m → ℕ) (k : ℕ) :=
  ∑ j ∈ Finset.range k, if h : j < m then n ⟨j,h⟩ else 0

def offset (n : Fin m → ℕ) (i : Fin m) := partialCount n i.val

lemma partial_succ (n : Fin m → ℕ) (i : Fin m) :
    partialCount n (i.val+1) = partialCount n i.val + n i := by
  simp [partialCount, Finset.sum_range_succ, i.isLt]

lemma offsets_disjoint (n : Fin m → ℕ) :
    Pairwise fun i j => Disjoint (Finset.Ico (offset n i) (offset n i + n i))
      (Finset.Ico (offset n j) (offset n j + n j)) := by
  have h : ∀ i j : Fin m, i < j → offset n i + n i ≤ offset n j := by
    intro i j hij
    unfold offset
    rw [← partial_succ]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (show i.val + 1 ≤ j.val from hij))
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro k hi hj
  rw [Finset.mem_Ico] at hi hj
  rcases lt_or_gt_of_ne hij with hlt|hgt
  · exact (hi.2.trans_le ((h i j hlt).trans hj.1)).false
  · exact (hj.2.trans_le ((h j i hgt).trans hi.1)).false

def differences (x : Fin (m+1) → ℕ) (i : Fin m) := x i.succ - x i.castSucc

lemma recover_total {x : Fin (m+1) → ℕ} (h₀ : x 0 = 0) (hx : Monotone x)
    (k : Fin (m+1)) : partialCount (differences x) k.val = x k := by
  induction k using Fin.induction with
  | zero => simp [partialCount, h₀]
  | succ i ih =>
    rw [Fin.val_succ, partial_succ, ← Fin.val_castSucc i, ih]
    exact Nat.add_sub_of_le (hx Fin.castSucc_lt_succ.le)

end TetrominoDeposition.Cell
