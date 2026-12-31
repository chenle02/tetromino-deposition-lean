/-
Le Chen. T:line-variance (c), ordinary shares in L:jar-meeting. Book, Chapter 13.
-/
module

public import TetrominoDeposition.EveryJar.MeetingTarget
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.EveryJar.Meeting

/-- The count is measurable on all records, with infinity allowed. -/
def sharePopulation (Z : ℤ → ℤ) : ℝ≥0∞ :=
  ∑' y, if Z y = 0 then (1 : ℝ≥0∞) else 0

/-- Divide the truncated count equally among descendants of zero.
The reader is total even off the event of finite descent. -/
def share (d : ℕ) (Z : ℤ → ℤ) (y : ℤ) : ℝ≥0∞ :=
  if Z y = 0 then min (sharePopulation Z) (d : ℝ≥0∞) / sharePopulation Z else 0

lemma measurable_share (d : ℕ) (y : ℤ) : Measurable fun Z => share d Z y := by
  have hm (i : ℤ) : MeasurableSet {Z : ℤ → ℤ | Z i = 0} :=
    measurableSet_eq_fun (measurable_pi_apply i) measurable_const
  have hp : Measurable sharePopulation :=
    Measurable.tsum fun i => Measurable.ite (hm i) measurable_const measurable_const
  simp only [share, div_eq_mul_inv]
  exact Measurable.ite (hm y) ((hp.min measurable_const).mul hp.inv) measurable_const

lemma share_le_one (d : ℕ) (Z : ℤ → ℤ) (y : ℤ) : share d Z y ≤ 1 := by
  unfold share
  split
  · exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact min_le_left _ _)
  · exact zero_le_one

lemma share_eq_zero (d : ℕ) (Z : ℤ → ℤ) (y : ℤ) (h : Z y ≠ 0) : share d Z y = 0 :=
  ite_eq_right h

private lemma sum_share (d : ℕ) (Z : ℤ → ℤ) :
    (∑' y, share d Z y) =
      sharePopulation Z * (min (sharePopulation Z) (d : ℝ≥0∞) / sharePopulation Z) := by
  unfold sharePopulation
  rw [← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro y
  by_cases h : Z y = 0 <;> simp [share, sharePopulation, h]

/-- This bound is valid even on raw records with infinitely many descendants. -/
lemma sum_share_le (d : ℕ) (Z : ℤ → ℤ) : (∑' y, share d Z y) ≤ (d : ℝ≥0∞) := by
  rw [sum_share]
  exact ENNReal.mul_div_le.trans (min_le_right _ _)

/-- The zero-population case uses a zero numerator and contributes zero. -/
lemma total_share (d : ℕ) (Z : ℤ → ℤ) (h : {y | Z y = 0}.Finite) :
    (∑' y, share d Z y) = ((min {y | Z y = 0}.ncard d : ℕ) : ℝ≥0∞) := by
  have hp : sharePopulation Z = ({y | Z y = 0}.ncard : ℝ≥0∞) := by
    rw [sharePopulation, tsum_eq_sum (s := h.toFinset) fun i hi => ite_eq_right (by simpa using hi),
      Finset.sum_congr rfl (g := fun _ => (1 : ℝ≥0∞)) fun i hi => ite_eq_left (by simpa using hi),
      Finset.sum_const, nsmul_eq_mul, mul_one, ncard_eq_toFinset_card _ h]
  have hc : Monotone (Nat.cast : ℕ → ℝ≥0∞) := Nat.mono_cast
  rw [sum_share, hp, hc.map_min]
  exact ENNReal.mul_div_cancel' (fun hz => by simp [hz])
    (fun ht => (ENNReal.natCast_ne_top _ ht).elim)

end TetrominoDeposition.EveryJar.Meeting
