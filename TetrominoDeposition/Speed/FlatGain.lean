/-
Le Chen. Evolving the flat profile of slope a with the sticky slope u removed gives the score
at slope u + a at site 0 (I7, step (b)). Book, Chapter 14 ("replace P(j) by Aj on the same
clocks").
-/
module

public import TetrominoDeposition.Speed.RestartLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Speed

open Graphical Cell Ages

universe v

variable {Ω : Type v} [MeasurableSpace Ω] (X : Diagram Ω)

lemma evolveAt_flat {ω : Ω} (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) (u a s : ℝ) :
    evolveAt X u s (fun i => a * i) ω 0 = X.score 0 s (u + a) 0 ω := by
  have hd0 : X.d ≠ 0 := (d_pos X).ne'
  have e : (X.slab 0 s).val.2 = X.physical s := by rw [slab_zero_eq]; rfl
  simp only [evolveAt, Diagram.evolve, Diagram.score]
  rw [lineScore_flow hn hd, slab_zero_start, e]
  have hf : (fun i : ℤ => (a * (i:ℝ) + u * i) / X.d) = fun x : ℤ => (u + a) / X.d * x := by
    funext i; field_simp; ring
  rw [hf]
  simp

/-- The mean gain from the flat profile of slope a is the mean score at u + a. -/
lemma integral_evolveAt_flat (u a s : ℝ) :
    ∫ ω, evolveAt X u s (fun i => a * i) ω 0 ∂X.law = X.mean s (u + a) := by
  refine integral_congr_ae ?_
  filter_upwards [search_event X.clocks.1] with ω hω
  exact evolveAt_flat X hω.1 hω.2 u a s

end TetrominoDeposition.Speed
