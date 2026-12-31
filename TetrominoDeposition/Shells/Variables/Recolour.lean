/-
Le Chen. Recover a binary arrival word from nondecreasing colour counts. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Bands
public import TetrominoDeposition.Cell.QuietCut

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Graphical (Time Counts)
open Cell (RecordZ Bits)

/-- Extend the first cumulative count to the integer ranks skipped
by the sum. At ranks attained by the sum, there is no freedom. -/
def ranks (f g : Time → ℕ) (k : ℕ) : Set ℕ :=
  insert 0 {j | ∃ t, j ≤ f t ∧ j + g t ≤ k}

def prefixCount (f g : Time → ℕ) (k : ℕ) := sSup (ranks f g k)

variable (f g : Time → ℕ)

lemma ranks_bound (k : ℕ) : BddAbove (ranks f g k) := by
  refine ⟨k, ?_⟩
  rintro j (rfl|⟨t,_,h⟩) <;> omega

lemma prefix_step (k : ℕ) : prefixCount f g k ≤ prefixCount f g (k+1) ∧
    prefixCount f g (k+1) ≤ prefixCount f g k + 1 := by
  constructor
  · apply csSup_le (insert_nonempty _ _)
    rintro j hj
    apply le_csSup (ranks_bound f g (k+1))
    rcases hj with rfl|⟨t,hj,hg⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨t,hj,Nat.le_succ_of_le hg⟩
  · apply csSup_le (insert_nonempty _ _)
    rintro j (rfl|⟨t,hj,hg⟩)
    · omega
    · by_cases h : j = 0
      · omega
      have hh : j-1 ∈ ranks f g k := Or.inr ⟨t,by omega,by omega⟩
      have := le_csSup (ranks_bound f g k) hh
      unfold prefixCount
      omega

lemma prefix_at (hf : Monotone f) (hg : Monotone g) (t : Time) :
    prefixCount f g (f t + g t) = f t := by
  refine le_antisymm (csSup_le (insert_nonempty _ _) ?_)
    (le_csSup (ranks_bound _ _ _) (Or.inr ⟨t,le_rfl,le_rfl⟩))
  rintro j (rfl|⟨s,hs,ht⟩)
  · omega
  · rcases le_total s t with h|h
    · exact hs.trans (hf h)
    · exact Nat.le_of_add_le_add_right ((Nat.add_le_add_left (hg h) _).trans ht)

def nextBit (k : ℕ) := decide (prefixCount f g k < prefixCount f g (k+1))

lemma tally_rank (k : ℕ) : Cell.tally true (nextBit f g) k = prefixCount f g k := by
  induction k with
  | zero =>
    have hz : prefixCount f g 0 = 0 := by
      apply Nat.eq_zero_of_le_zero
      apply csSup_le (insert_nonempty _ _)
      rintro j (rfl|⟨t,_,h⟩) <;> omega
    rw [hz]
    simp [Cell.tally, Cell.pick, Cell.splitCount, Cell.hits]
  | succ k ih =>
    obtain ⟨ha,hb⟩ := prefix_step f g k
    rw [Cell.tally_step, ih]
    simp only [nextBit, decide_eq_true_eq]
    split <;> omega

end TetrominoDeposition.Shells.Variables
