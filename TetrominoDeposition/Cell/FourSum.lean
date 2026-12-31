module

public import Mathlib.Combinatorics.SetFamily.FourFunctions
public import TetrominoDeposition.Cell.AtomMass

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical


/-- Use finite parts of the lattice of counts, without a truncation
that would require all entries to lie below a common ceiling. -/
lemma four_sum {L : Type*} [DistribLattice L] (a b c d : L → ℝ)
    (na : 0 ≤ a) (nb : 0 ≤ b) (nc : 0 ≤ c) (nd : 0 ≤ d)
    {s t u v : ℝ} (ha : HasSum a s) (hb : HasSum b t)
    (hc : HasSum c u) (hd : HasSum d v)
    (h : ∀ x y, a x * b y ≤ c (x ⊓ y) * d (x ⊔ y)) :
    s * t ≤ u * v := by
  classical
  have hle (S : Finset L) : (∑ x ∈ S, a x) * ∑ x ∈ S, b x ≤ u * v := by
    apply (four_functions_theorem a b c d na nb nc nd h S S).trans
    rw [← hc.tsum_eq, ← hd.tsum_eq]
    exact mul_le_mul (hc.summable.sum_le_tsum _ fun i _ => nc i)
      (hd.summable.sum_le_tsum _ fun i _ => nd i)
      (Finset.sum_nonneg fun i _ => nd i) (tsum_nonneg nc)
  exact le_of_tendsto ((show Tendsto _ _ (nhds s) from ha).mul (show Tendsto _ _ (nhds t) from hb)) (Eventually.of_forall hle)

end TetrominoDeposition.Cell
