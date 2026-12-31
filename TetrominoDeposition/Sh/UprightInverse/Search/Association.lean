/-
Le Chen. I9c, strict doubling. Book, Chapter 20. Adapted from SQ1 Q11,
Sh/Duration/Association.lean.
-/
module

public import TetrominoDeposition.Sh.UprightInverse.Search.EndpointInsert
public import TetrominoDeposition.Sh.AnchorLawsProof
public import TetrominoDeposition.Cell.AssociationClosure

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter

namespace TetrominoDeposition.Sh.Upright.Inverse.Search

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {N : Ω → Counts}

lemma endpointField_real (hc : Clocks P N)
    (t : Time) (J : Set ℤ) (R : ℤ → ℤ → ℝ) :
    P.real {ω | endpointBound (N ω) t J R} =
      P.real {ω | Cell.fieldOf (N ω) full ∈ endpointField t J R} := by
  apply measureReal_congr
  filter_upwards [Cell.search_event hc] with ω hω
  exact (endpointField_iff hω.1 t J R).symm

/-- Apply this to the translated small intervals covering the output range. -/
lemma endpoint_product (hc : Clocks P N) (t : Time) {ι : Type} [Fintype ι]
    (J : ι → Set ℤ) (R : ι → ℤ → ℤ → ℝ) :
    (∏ i, P.real {ω | endpointBound (N ω) t (J i) (R i)}) ≤
      P.real {ω | ∀ i, endpointBound (N ω) t (J i) (R i)} := by
  have h := (Cell.association 1 Ω P N (fun _ => full) (Sh.Anchor.full_marked hc)).2
    ι false (fun i => endpointField t (J i) (R i))
    (fun i => endpointField_meas t (J i) (R i))
    (fun i => endpointField_down hc t (J i) (R i))
  refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
  · exact Finset.prod_congr rfl fun i _ => endpointField_real hc t (J i) (R i)
  apply measureReal_congr
  filter_upwards [Cell.search_event hc] with ω hω
  exact forall_congr' fun i => endpointField_iff hω.1 t (J i) (R i)

/-- The local shortfall and global penalized ceiling may overlap arbitrarily. -/
lemma endpoint_pair (hc : Clocks P N) (t : Time) (J : Set ℤ) (R : ℤ → ℤ → ℝ)
    (J' : Set ℤ) (R' : ℤ → ℤ → ℝ) :
    P.real {ω | endpointBound (N ω) t J R} * P.real {ω | endpointBound (N ω) t J' R'} ≤
      P.real ({ω | endpointBound (N ω) t J R} ∩ {ω | endpointBound (N ω) t J' R'}) := by
  have h := Cell.same_direction (Sh.Anchor.full_marked hc)
    (endpointField_meas t J R) (endpointField_meas t J' R')
    (up := false) (endpointField_down hc t J R) (endpointField_down hc t J' R')
  dsimp only at h
  refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
  · exact congrArg₂ (· * ·) (endpointField_real hc t J R) (endpointField_real hc t J' R')
  apply measureReal_congr
  filter_upwards [Cell.search_event hc] with ω hω
  exact and_congr (endpointField_iff hω.1 t J R) (endpointField_iff hω.1 t J' R')

end TetrominoDeposition.Sh.Upright.Inverse.Search
