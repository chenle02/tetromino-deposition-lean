/-
Le Chen. Selecting a tail about a median and comparing its ramps. Book, Chapter 14. Fixed
positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.TailRootTest
public import TetrominoDeposition.Cell.TimeAllowance

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {T t s d l : Time} {i j : ℕ} {k : ℤ} {b : Bool}
  {v B : ℝ → ℝ} {F G U V : Ω → ℝ} {E : Set Ω}
  {a w h X e c D q r g m z x y p ε δ Z A C L R S W π Y : ℝ}

lemma tail_duration (hH : H.Valid) (hw : |w| < a) (ht : 1 ≤ X) (x : ℝ) :
    X^((1:ℝ)/2-H.δ) ≤ envelope H v a w X x := by
  have hp := zero_lt_one.trans_le ht
  have hz := hH.hζ
  have he := Real.one_le_rpow_of_pos_of_le_one_of_nonpos (edge_pos hw)
    (min_le_left _ _) (neg_nonpos.mpr hH.hτ.le)
  have hd : X^((1:ℝ)/2-H.δ) ≤ durationFactor H X :=
    le_add_of_nonneg_right (by positivity)
  refine (hd.trans (le_mul_of_one_le_left (zero_le_one.trans (duration_ge hH ht))
    hH.hK)).trans ?_
  exact (le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans hH.hK)
    (zero_le_one.trans (duration_ge hH ht))) he).trans
    (le_mul_of_one_le_right (zero_le_one.trans (amplitude_ge hH hw ht))
      (Real.one_le_rpow (le_max_left _ _) hH.hε.le))

lemma fourth_ceiling (hr : 1 ≤ r) (hq : 0 < q)
    (hu : z*(r^(-q))^(1/(4*q)) ≤ L) :
    z ≤ L*r^((1:ℝ)/4) := by
  have hp := zero_lt_one.trans_le hr
  rw [← Real.rpow_mul hp.le,show -q*(1/(4*q)) = -(1/4) by field_simp,
    Real.rpow_neg hp.le,← div_eq_mul_inv] at hu
  exact (div_le_iff₀ (by positivity)).mp hu

end Chord

end TetrominoDeposition.Cell
