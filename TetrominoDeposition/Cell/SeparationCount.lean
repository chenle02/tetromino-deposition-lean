/-
Le Chen. Marked descendants on the line. Book, Chapters 13 and 14.
-/
module

public import TetrominoDeposition.Cell.FiniteDescendants

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open scoped ENNReal

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {B R : Ω → Bits} {α β : unitInterval} {r t : Time}
  {p : ParentHistory} {y : ℤ}

def separation (u : ℝ) (r t : Time) (m : ℕ) (p : ParentHistory) : ℝ≥0∞ :=
  if readAncestor u r t p 0 ≠ readAncestor u r t p m then 1 else 0

lemma separation_meas (u : ℝ) (r t : Time) (m : ℕ) : Measurable (separation u r t m) :=
  Measurable.ite (measurableSet_eq_fun (readAncestor_meas u r t).eval
    (readAncestor_meas u r t).eval).compl measurable_const measurable_const

lemma separation_edge (h : MarkedClocks α P N B) (R : Ω → Bits)
    (u : ℝ) (r t : Time) (m : ℕ) :
    ∀ᵐ ω ∂P, incoming u r t (separation u r t m) (parentRecord N B R ω) =
      (markedEdge (descendants u r t (parentRecord N B R ω)) m).encard := by
  filter_upwards [read_moved h R u r t] with ω hw
  rw [incoming,← mass_of_count]
  apply tsum_congr
  intro y
  let D := descendants u r t (parentRecord N B R ω)
  by_cases hy : y ∈ D
  · rw [indicator_of_mem hy]
    have hz : ancestor u r t (parentRecord N B R ω) y = 0 := hy
    have he : y ∈ markedEdge D m ↔ ancestor u r t (parentRecord N B R ω) (m+y) ≠ 0 := by
      simp only [markedEdge,mem_ofPred_eq,hy,true_and]
      rw [add_comm]
      rfl
    change separation u r t m _ = (markedEdge D m).indicator _ y
    simp only [separation,hw,zero_add,hz,indicator,he]
    split_ifs with h₁ h₂ h₂
    · rfl
    · exfalso; omega
    · exfalso; omega
    · rfl
  · rw [indicator_of_notMem hy,indicator_of_notMem (show y ∉ markedEdge D m from
      fun he => hy he.1)]

lemma separation_size (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (u : ℝ) (r t : Time) (m : ℕ) :
    ∀ᵐ ω ∂P, incoming u r t (separation u r t m) (parentRecord N B R ω) =
      ((min (descendants u r t (parentRecord N B R ω)).ncard m : ℕ) : ℝ≥0∞) := by
  filter_upwards [separation_edge h R u r t m,descendants_finite h hr u r t] with ω hs hd
  have hf := hd.1.subset (show markedEdge (descendants u r t (parentRecord N B R ω)) m ⊆
      descendants u r t (parentRecord N B R ω) from fun _ hy => hy.1)
  rw [hs,← hf.cast_ncard_eq,markedEdge_size hd.1 hd.2,ENat.toENNReal_coe]

end TetrominoDeposition.Cell
