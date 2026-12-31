/-
Le Chen. Expected maximum length of a marked strip list. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripMaximumMean
public import TetrominoDeposition.Cell.StripMaximumGrowth
public import TetrominoDeposition.Cell.StripMaximumTail
public import TetrominoDeposition.Cell.StripMarksClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Chord

open StripMaximum

universe v

/-- The expected maximum over all travel-limited lists in a parent. -/
theorem stripMaximum : StripMaximum.{v} := by
  intro C hc
  filter_upwards [growth C] with H hg A R n r K L S hn hs hr hk hl Ω _ P _ D hi hd M Y
  obtain ⟨hH,ha,he,hR⟩ := hg
  have ha' : 1 ≤ A := le_trans (by norm_num) ha
  have hp := zero_lt_one.trans_le ha'
  have hm := (stripMarks.{v} n r A S ha' hs hr Ω P D hi hd).2.2
  have hmeas : ∀ j < n, NullMeasurableSet (markedList M j K L) P :=
    fun j _ => (hm j K L).1
  refine ⟨StripMaximum.integrable hmeas,length_le M K L,fun _ hj _ => length_ge hj,?_⟩
  have hq : (n:ℝ) * A^(-(2065:ℝ)) = A^(-(65:ℝ)) := by
    rw [hn,Real.rpow_neg hp.le,Real.rpow_neg hp.le,Real.rpow_ofNat,Real.rpow_ofNat]
    field_simp
  refine (expected hmeas (t:=n*A^(-(65:ℝ))) (q:=A^(-(2065:ℝ)))
    (by positivity) (by positivity) ?_).trans_eq ?_
  · intro j hj ht
    exact (hm j K L).2.trans (tail hH ha hc he hR hn hk hl hj ht)
  · rw [hq]
    ring

end TetrominoDeposition.Cell
