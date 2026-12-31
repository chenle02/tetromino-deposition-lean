/-
Le Chen. One maximizing path and avoidance of moving strips. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.AvoidSpan

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {F : ℤ → Set Time} {n : Counts} {b : Bits} {T s t r : Time}
  {y c : ℤ} {top : Bool} {l : List ℤ} {u : ℝ} {X Y : Counts × Bits}

lemma clear_test {Ω : Type*} [MeasurableSpace Ω] {p q : Ω → Time}
    (hf : OrdConnected (F y)) (hp : Measurable p) (hq : Measurable q) :
    MeasurableSet {x | clearSpan F y (p x) (q x)} := by
  let L : Set Time := {z | ∃ a ∈ F y, a ≤ z}
  let U : Set Time := {z | ∃ b ∈ F y, z ≤ b}
  have hl : OrdConnected L := by
    refine ⟨fun _ ⟨a,ha,h⟩ _ _ _ hz => ⟨a,ha,h.trans hz.1⟩⟩
  have hu : OrdConnected U := by
    refine ⟨fun _ _ _ ⟨b,hb,h⟩ _ hz => ⟨b,hb,hz.2.trans h⟩⟩
  rw [← MeasurableSet.compl_iff]
  change MeasurableSet {x | ¬ clearSpan F y (p x) (q x)}
  simp only [span_hit hf]
  exact (measurableSet_le hp hq).inter ((hq hl.measurableSet).inter (hp hu.measurableSet))

lemma query_upper (hr : r ∈ queryTimes top 0 t) : r ∈ Ioc 0 t := by
  cases top
  · exact Ioo_subset_Ioc_self hr
  exact hr

end Chord

end TetrominoDeposition.Cell
