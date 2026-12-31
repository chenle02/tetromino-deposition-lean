/-
Le Chen. I9c, strict doubling. Book, Chapter 20. Adapted from SQ1 Q11,
Sh/Duration/Joint.lean.
-/
module

public import TetrominoDeposition.Sh.UprightInverse.Search.Association

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh.Upright.Inverse.Search

open Graphical

lemma endpoint_joint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts} (hN : Clocks P N)
    (t : Time) (J : Set ℤ) (R : ℤ → ℤ → ℝ) (J' : Set ℤ) (R' : ℤ → ℤ → ℝ)
    {p : ℝ} (hp : p ≤ P.real {ω | endpointBound (N ω) t J R})
    (hq : 1/2 ≤ P.real {ω | endpointBound (N ω) t J' R'}) :
    p/2 ≤ P.real (N ⁻¹' (endpointEvent t J R ∩ endpointEvent t J' R')) := by
  rw [div_eq_mul_one_div]
  refine (mul_le_mul hp hq (by norm_num) measureReal_nonneg).trans
    ((endpoint_pair hN t J R J' R').trans_eq ?_)
  apply measureReal_congr
  filter_upwards [Cell.search_event hN] with ω hω
  exact and_congr (endpointEvent_iff hω.1 t J R).symm (endpointEvent_iff hω.1 t J' R').symm

end TetrominoDeposition.Sh.Upright.Inverse.Search
