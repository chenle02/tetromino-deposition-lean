/-
Le Chen. Spatial differences at a fixed positive sticky fraction. Book, Chapter 14. For the
competing sources used here, Chapter 13 credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.SpatialLogTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped Topology Classical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {T : Time} {u b c d r x K L J C : ℝ} {m n j : ℕ} {y : ℤ}

def priceMesh (J : ℝ) := Finset.Icc (-(⌈16*(1+J)⌉₊:ℤ)) (⌈16*(1+J)⌉₊:ℤ)

lemma mesh_covers (hx : |x| ≤ 8*J+1) :
    ∃ i ∈ priceMesh J, 0 < (i:ℝ)/2-x ∧ (i:ℝ)/2-x ≤ 1/2 := by
  let i := ⌊2*x⌋+1
  have hl : 2*x < (i:ℝ) := by simp [i]
  have hr : (i:ℝ) ≤ 2*x+1 := by
    unfold i
    push_cast
    linarith [Int.floor_le (2*x)]
  let R := ⌈16*(1+J)⌉₊
  have he : 16*(1+J) ≤ (R:ℝ) := Nat.le_ceil _
  have ha : -(R:ℤ) ≤ i := by
    have : -((R:ℤ):ℝ) ≤ (i:ℝ) := by push_cast; linarith [(abs_le.mp hx).1]
    exact_mod_cast this
  have hb : i ≤ (R:ℤ) := by
    have : (i:ℝ) ≤ (R:ℝ) := by linarith [(abs_le.mp hx).2]
    exact_mod_cast this
  exact ⟨i,Finset.mem_Icc.mpr ⟨ha,hb⟩,by linarith,by linarith⟩

lemma mesh_size (hJ : 0 ≤ J) : ((priceMesh J).card:ℝ) ≤ 35*(1+J) := by
  have eq : (priceMesh J).card = 2*⌈16*(1+J)⌉₊+1 := by
    rw [priceMesh,Int.card_Icc]
    omega
  rw [eq]
  push_cast
  linarith [Nat.ceil_lt_add_one (show 0 ≤ 16*(1+J) by positivity)]

end Competition

end TetrominoDeposition.Cell
