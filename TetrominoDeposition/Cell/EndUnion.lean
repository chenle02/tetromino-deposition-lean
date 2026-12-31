/-
Le Chen. The common speed on the line, its mean formula and its response to tilt. Book,
Chapter 4.
-/
module

public import TetrominoDeposition.Cell.EndEvents

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω]

lemma end_count (K m : ℕ) :
    ((endSites K m).card : ℝ) = 2*(4*K*m:ℝ)+1 := by
  have e : (endSites K m).card = 2*(4*K*m)+1 := by
    rw [endSites,Int.card_Icc]
    omega
  exact_mod_cast e

lemma end_union (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → Counts) (B : Ω → Marks)
    (side : EndFixed) (u b C c : ℝ) (K m : ℕ)
    (hh : ∀ z, P.real {ω | b < scoreFromZero N B (opposite side) u z m ω / (m:ℝ)}
       ≤ C * Real.exp (-c*m)) :
    P.real (highOpposite N B side u b K m) ≤
      (2*(4*K*m:ℝ)+1) * (C * Real.exp (-c*m)) := by
  unfold highOpposite
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_sum (fun z (_ : z ∈ endSites K m) => hh z)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,end_count]

end TetrominoDeposition.Cell
