/-
Le Chen. The output line score of slope u over a window is the real flow over that window from
the straight profile of slope u, minus the straight profile at the fixed site. So a gradient
of the sticky diagram is d times a gradient of the flow from the straight start. (M2).
-/
module

public import TetrominoDeposition.Speed.GradientIntegrable
public import TetrominoDeposition.Cell.Tilt

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Speed

open Graphical Cell Ages

universe v

variable {n : Counts} {b : Marks}

/-- The line score as the flow from the straight start. -/
lemma lineScore_flow (hn : good n) (hd : exactDepth n) (z : ℤ) (w : Window) (u : ℝ) :
    lineScore n b z w .output u =
      flow realStep n b w.val.1 (fun x => u * x) w.val.2 z - u * z := by
  have hP := (scoreLaws.{0}.1 n hn hd b z w .output u).1
  obtain ⟨x, q, hp, hf⟩ := winner (b := b) hn w.property (fun x => u * x) z
  apply le_antisymm
  · obtain ⟨⟨i, k⟩, hik, he⟩ := hP.1
    have hs := score_le (b := b) hn w.property (fun x => u * x) hik
    simp only [EndFixed.start, EndFixed.finish] at hs
    rw [← he]
    simp only [pay, EndFixed.start, EndFixed.finish, zero_add, Int.cast_zero, sub_zero]
    push_cast at hs
    linarith
  · have hmem : ((x - z, q) : ℤ × ℤ) ∈ choices n b z w .output := by
      show passage n b w.val.1 w.val.2 (z + (x - z)) z = ↑q
      rwa [add_sub_cancel]
    have := hP.2 ⟨_, hmem, rfl⟩
    simp only [pay, EndFixed.start, EndFixed.finish, zero_add, Int.cast_zero, sub_zero] at this
    rw [hf]
    push_cast at this
    linarith

variable {Ω : Type v} [MeasurableSpace Ω] (X : Diagram Ω)

/-- A gradient of the sticky diagram as d times a gradient of the flow. -/
theorem gradient_flow {ω : Ω} (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) (a p u : ℝ)
    (y : ℤ) :
    X.gradient a p u y ω = X.d * grad (flow realStep (X.N ω) (marks (X.B ω))
      (X.slab a p).val.1 (fun x => u / X.d * x) (X.slab a p).val.2) y := by
  unfold Diagram.gradient bond grad
  simp only [scores]
  rw [lineScore_flow hn hd, lineScore_flow hn hd]
  push_cast
  ring

end TetrominoDeposition.Speed
