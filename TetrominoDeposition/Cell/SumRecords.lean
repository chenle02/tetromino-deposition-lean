/-
Le Chen. Paying for a window chosen from the ordinary list. Book, Chapters 13 and 14. For the
comparison, Chapter 13 credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.WindowGainTarget
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {d : ℤ} {L : ℕ} [NeZero L] {s t T : Time}
  {U W X A D V : List (Label L)} {p : ℤ → Bool} {J : GapTag}
  {y : ℤ} {u b : ℝ} {m : ℕ}

lemma multiply_real {E G : Set Ω} {c : ℝ} (hc : 0 ≤ c) :
    c * P.real E ≤ P.real G ↔ ENNReal.ofReal c * P E ≤ P G := by
  rw [← ENNReal.ofReal_le_ofReal_iff measureReal_nonneg,ENNReal.ofReal_mul hc,
    ofReal_measureReal,ofReal_measureReal]

lemma compare_union {I : Type} [Countable I] (F : I → Set Ω) (G : Set Ω)
    (hf : ∀ i, MeasurableSet (F i)) (hg : MeasurableSet G)
    (hd : Pairwise (fun i j => Disjoint (F i) (F j)))
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, c * P.real (F i) ≤ P.real (F i ∩ G)) :
    c * P.real (⋃ i, F i) ≤ P.real ((⋃ i, F i) ∩ G) := by
  have hs : Pairwise (fun i j => Disjoint (F i ∩ G) (F j ∩ G)) :=
    fun _ _ ne => (hd ne).mono inter_subset_left inter_subset_left
  rw [multiply_real hc,iUnion_inter,measure_iUnion hd hf,
    measure_iUnion hs (fun i => (hf i).inter hg),← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun i => (multiply_real hc).mp (h i)

end Competition

end TetrominoDeposition.Cell
