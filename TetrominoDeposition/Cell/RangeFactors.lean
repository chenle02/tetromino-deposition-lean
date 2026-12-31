/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.WidthFraction

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {n : Counts} {b : ℝ} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C L R ν Z A U Y : ℝ}

variable {J W η ρ z₀ : ℝ}

lemma range_edge_factor (ho : RangeOrder H q R A) (hb : |b| < a)
    (hs : rangeSlope v a b L h R w) :
    (edgeDist a w)^(-H.τ) ≤ 2*(edgeDist a b)^(-H.τ) := by
  have h₁ := edge_pos hb
  have h₂ := edge_pos hs.1
  have hr := zero_lt_one.trans_le ho.period
  have hu := Real.rpow_le_rpow h₁.le hs.2.1 ho.valid.hτ.le
  rw [Real.mul_rpow (by positivity) h₂.le] at hu
  have h₃ := hu.trans (mul_le_mul_of_nonneg_right ho.edge (Real.rpow_nonneg h₂.le _))
  rw [Real.rpow_neg h₂.le,Real.rpow_neg h₁.le,← one_div,← one_div,← mul_div_assoc,mul_one,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [h₃]

lemma range_width_factor (ho : RangeOrder H q R A) (hη : 0 < η)
    (hD : 1 ≤ width v a X w e) (hW : 1 ≤ width v a L b h)
    (hwidth : width v a X w e ≤ R^6*(η*width v a L b h)) :
    (lifted v a w X e)^H.ε ≤ 2*η^H.ε*(lifted v a b L h)^H.ε := by
  have hr := zero_lt_one.trans_le ho.period
  have hw := zero_lt_one.trans_le hW
  unfold lifted
  rw [max_eq_right hD,max_eq_right hW]
  refine (Real.rpow_le_rpow (zero_le_one.trans hD) hwidth ho.valid.hε.le).trans ?_
  rw [Real.mul_rpow (by positivity) (mul_pos hη hw).le,Real.mul_rpow hη.le hw.le,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ho.width (by positivity)) (by positivity)

end Chord

end TetrominoDeposition.Cell
