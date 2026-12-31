module

public import TetrominoDeposition.Cell.CylinderApprox

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable (S : Finset Tag) (m : ℕ) {t : ℕ → Time}

/-- A common time schedule for the tags appearing in a finite test. -/
def sampleGrid (ht : Monotone t) : Bins (S × Fin m) where
  tag i := i.1.val
  lo i := t i.2.val
  hi i := t (i.2.val + 1)
  le i := ht (Nat.le_succ _)
  apart i j hij he := by
    rcases lt_trichotomy i.2.val j.2.val with h|h|h
    · exact Set.disjoint_left.mpr fun _ hu hv => hv.1.not_ge (hu.2.trans (ht h))
    · exact (hij (Prod.ext (Subtype.ext he) (Fin.ext h))).elim
    · exact Set.disjoint_left.mpr fun _ hu hv => hu.1.not_ge (hv.2.trans (ht h))

def gridSum (y : S × Fin m → ℕ) (p : S) (k : ℕ) :=
  reconstruct (fun n => if h : n < m then y (p,⟨n,h⟩) else 0) k

lemma gridSum_correct (ht : Monotone t) (h₀ : t 0 = 0) {x : ClockField}
    (hx : ∀ p, x p 0 = 0 ∧ Monotone (x p)) (p : S) {k : ℕ} (hk : k ≤ m) :
    gridSum S m ((sampleGrid S m ht).counts x) p k = x p (t k) := by
  refine Eq.trans ?_ (reconstruct_eq h₀ ht (hx p).1 (hx p).2 k)
  unfold gridSum reconstruct
  refine Finset.sum_congr rfl fun n hn => ?_
  simp only [dite_eq_left (lt_of_lt_of_le (Finset.mem_range.mp hn) hk)]
  rfl

end TetrominoDeposition.Cell
