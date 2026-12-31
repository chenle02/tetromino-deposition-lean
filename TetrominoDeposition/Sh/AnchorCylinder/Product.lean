/- Le Chen. Square V.3. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.AnchorPanelTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.AnchorCylinder
open Graphical Shells Anchor Exchange Cuts Refill AnchorTestCount
open Shells.Variables (Scales)
universe u

open AnchorPanel

namespace Bands

variable {L R : Weights} {n : Counts} {p q : History}
  {a b c d v h g : ℝ} {I J : Set ℤ}

/-- Use the actual finite indices of both covers, with all repetitions. -/
abbrev Index (L R : Weights) := Fin L.1 × Fin R.1

def wt (L R : Weights) (i : Index L R) := weight L i.1 * weight R i.2

def visits (L : Weights) (p : History) (i : Fin L.1) :=
  p.site (face L i) = site L i

def both (L R : Weights) (p : History) (i : Index L R) :=
  visits L p i.1 ∧ visits R p i.2

lemma nonneg (hl : Covers n a b v h I L) (hr : Covers n c d v g J R)
    (i : Index L R) : 0 ≤ wt L R i :=
  mul_nonneg (hl.1 _ i.1.isLt).2 (hr.1 _ i.2.isLt).2

lemma total (L R : Weights) : (∑ i, wt L R i) = mass L * mass R := by
  rw [Fintype.sum_prod_type]
  simp only [wt,← Finset.mul_sum,← Finset.sum_mul]
  unfold AnchorPanel.mass
  rw [← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range]

lemma collect (hl : Covers n a b v h I L) (hp : path n (before a) (after b) p)
    (hi : p.Confined none I) (hc : cost v p ≤ h) :
    1 ≤ ∑ i : Fin L.1, if visits L p i then weight L i else 0 := by
  have hh := hl.2 p hp hi hc
  rw [← Fin.sum_univ_eq_sum_range] at hh
  refine hh.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  by_cases h : p.site (face L i) = site L i <;> simp [visits,h]

lemma collect_both (hl : 1 ≤ ∑ i : Fin L.1, if visits L p i then weight L i else 0)
    (hr : 1 ≤ ∑ i : Fin R.1, if visits R p i then weight R i else 0) :
    1 ≤ ∑ i : Index L R, if both L R p i then wt L R i else 0 := by
  refine (one_le_mul_of_one_le_of_one_le hl hr).trans_eq ?_
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hi : visits L p i <;> by_cases hj : visits R p j <;> simp [wt,both,hi,hj]

lemma mass_nonneg (hl : Covers n a b v h I L) : 0 ≤ mass L :=
  Finset.sum_nonneg fun i hi => (hl.1 i (Finset.mem_range.mp hi)).2

lemma total_le (hl : Covers n a b v h I L) (hr : Covers n c d v g J R)
    {K : ℝ} (hu : mass L ≤ K) (hv : mass R ≤ K) : (∑ i, wt L R i) ≤ K*K := by
  rw [total]
  exact mul_le_mul hu hv (mass_nonneg hr) ((mass_nonneg hl).trans hu)

end Bands

end TetrominoDeposition.Sh.AnchorCylinder
