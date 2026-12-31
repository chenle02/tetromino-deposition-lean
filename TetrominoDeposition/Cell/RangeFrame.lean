/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.StripTotal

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

/-- Scale data for one deterministic window. L is the piece length,
D the width at T, h the height at L. -/
structure RangeFrame (H : TailParameters) (v : ℝ → ℝ)
    (a b T R A r q L D h : ℝ) : Prop where
  ord : RangeOrder H q R A
  convex : ConvexOn ℝ univ v
  even : ∀ x, v (-x) = v x
  slope : |b| < a
  time : 1 ≤ T
  duration : 1 ≤ L
  length : L ≤ 2*T
  ceiling : 2*T ≤ tp T 1002
  height : tp T 499 ≤ h
  equation : h = r*envelope H v a b L h
  widthLo : 1 ≤ width v a L b h
  widthHi : width v a L b h ≤ 2*D
  widthRatio : D ≤ R*width v a L b h
  bigD : 1 ≤ D
  strip : R^8*D+2 ≤ T^2
  level : 1 ≤ r
  levelHi : r ≤ T
  period : R^((12020:ℝ)) ≤ T
  margin : T^(-(1:ℝ)/2000) ≤ edgeDist a b
  tiny : R ≤ T^((1:ℝ)/2000)
  minSite : a ≤ tp T 480
  velocity : v 0+a ≤ tp T 248

lemma RangeFrame.width (hf : RangeFrame H v a b T R A r q L D h) :
    R^8*D ≤ R^9*width v a L b h :=
  (mul_le_mul_of_nonneg_left hf.widthRatio (by positivity)).trans_eq (by ring)

lemma RangeFrame.edge (hf : RangeFrame H v a b T R A r q L D h)
    (hw : rangeSlope v a b L h R w) : tp T (-3) ≤ edgeDist a w := by
  have ht := zero_lt_one.trans_le hf.time
  have hr := zero_lt_one.trans_le hf.ord.period
  refine (mul_le_mul_iff_right₀ (by positivity : 0 < R^5)).mp
    (le_trans ?_ (hf.margin.trans hw.2.1))
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hf.tiny 5)
    (tp_pos hf.time _).le).trans_eq ?_
  unfold tp
  rw [← Real.rpow_mul_natCast ht.le,← Real.rpow_add ht]
  norm_num

end Chord

end TetrominoDeposition.Cell
