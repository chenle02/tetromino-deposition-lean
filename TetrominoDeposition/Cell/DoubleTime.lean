/-
Le Chen. Rate-two candidates with independent fair retention. For the fixed-fraction meeting
argument, Chapter 13.
-/
module

public import TetrominoDeposition.Cell.ProposalTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {K : Bits} {i : ℤ} {t s : Time} {w : Set Time} {k : ℕ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits}

open scoped Topology

lemma double_strict : StrictMono (fun t : Time => 2*t) :=
  fun _ _ h => mul_lt_mul_of_pos_left h (by norm_num)

lemma double_tends_left (t : Time) :
    Tendsto (fun r : Time => 2*r) (𝓝[<] t) (𝓝[<] (2*t)) := by
  have h : Continuous (fun r : Time => 2*r) := by fun_prop
  exact h.continuousWithinAt.tendsto_nhdsWithin (fun _ hr => double_strict hr)

lemma candidates_cadlag (hn : regular n) (i : ℤ) : IsCadlag (candidates n i) := by
  have h : Continuous (fun r : Time => 2*r) := by fun_prop
  exact ⟨fun t => ((hn i).2.2.1.isRightContinuous (2*t)).comp
    (f:=fun r => 2*r) h.continuousWithinAt (fun _ hr => double_strict hr),
    fun t => ⟨_,((hn i).2.1.tendsto_leftLim (2*t)).comp (double_tends_left t)⟩⟩

lemma candidates_left (hn : regular n) (ht : 0 < t) (i : ℤ) :
    leftLim (candidates n i) t = leftLim (n i) (2*t) := by
  have := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  exact leftLim_eq_of_tendsto (((hn i).2.1.tendsto_leftLim (2*t)).comp (double_tends_left t))

lemma candidates_ring (hn : regular n) : ring (candidates n) i t ↔ ring n i (2*t) := by
  by_cases ht : 0 < t
  · rw [ring,ring,candidates_left hn ht,and_iff_right ht,
      and_iff_right (mul_pos (by norm_num) ht)]
    rfl
  · have he : t = 0 := le_antisymm (le_of_not_gt ht) bot_le
    simp [he,ring]

end TetrominoDeposition.Cell
