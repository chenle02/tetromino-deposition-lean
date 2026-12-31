/-
Le Chen. Independent complete blocks and simultaneous shortfall. Book L:rc-late, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.LateLower.Independence
public import TetrominoDeposition.Ring.LateLower.Cuts
public import TetrominoDeposition.Ring.ShiftLow.Target

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Late

open Graphical Lift Returns
attribute [local instance] Lift.wordSpace Lift.wordSingleton

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Cell.Bits} {L : ℕ} [NeZero L]

/-- A band of radius L reads every residue. -/
def lowWords (L : ℕ) [NeZero L] (h : ℝ) : Set (List (Letter L)) :=
  {w | Intervals.lowBand w 0 (L:ℝ) h}

lemma low_all {w : List (Letter L)} {h : ℝ} (hw : w ∈ lowWords L h) (x : ZMod L) :
    run w 0 x ≤ h := by
  change Intervals.lowBand w 0 (L:ℝ) h at hw
  have he : |((↑x.val : ℤ):ℝ) - ↑(0:ℤ)| ≤ (L:ℝ) := by
    rw [Int.cast_zero,sub_zero,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr x.val_lt.le
  simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using hw x.val he

def event (L : ℕ) [NeZero L] (N : Ω → Counts) (M : Ω → Cell.Bits)
    (t : Time) (T h : ℝ) (i : ℕ) : Set Ω :=
  window L N M (cut t T i) (cut t T (i+1)) ⁻¹' lowWords L h

/-- The intervening word can be empty for consecutive blocks. -/
lemma pair_events (L : ℕ) [NeZero L] (hm : MarkedClocks α P N M)
    (t : Time) (T h : ℝ) {i j : ℕ} (hij : i ≠ j) :
    let E := event L N M t T h
    P.real (E i ∩ E j) = P.real (E i) * P.real (E j) := by
  intro E
  have aux {i j : ℕ} (hi : i < j) :
      P.real (E i ∩ E j) = P.real (E i) * P.real (E j) := by
    have hmono := cut_mono t T
    have hp := (three_words L hm (hmono (Nat.le_succ i)) (hmono (Nat.succ_le_of_lt hi))
      (hmono (Nat.le_succ j))).2
    have md := (to_countable (lowWords L h)).measurableSet
    exact (congrArg ENNReal.toReal (hp.measure_inter_preimage_eq_mul _ _ md md)).trans
      ENNReal.toReal_mul
  rcases lt_or_gt_of_ne hij with hi|hi
  · exact aux hi
  · rw [inter_comm,mul_comm]
    exact aux hi

end TetrominoDeposition.Ring.Late
