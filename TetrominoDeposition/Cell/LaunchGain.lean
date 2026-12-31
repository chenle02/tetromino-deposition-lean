/-
Le Chen. Local observations of one-cell scores on the line. Book, Chapter 14, physical clock.
-/
module

public import TetrominoDeposition.Cell.LaunchCost

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {A K : Finset ℤ} {i j : ℤ} {p : Tag} {u t r θ : ℝ}

variable {F G : Profile ℝ → ℝ} {T : ℝ}

lemma mean_gain (hf : LocalRead A F) (h : MarkedClocks α P N B)
    (hα : 0 < (α:ℝ)) (u : ℝ) (p : Tag) (t : ℝ) :
    let a := readMean P N B u (F ∘ siteLaunch u p) t - readMean P N B u F t
    0 ≤ a ∧ a ≤ 1 + 2 * (bondCost α + |u|) := by
  let Y := scoreProfile N B u t
  let X := sampleScores N (marks ∘ B)
  let D ω := jumpCost (X ω) (initialWindow t.toNNReal) u p.1
  have hi : Integrable (F ∘ Y) P := hf.test.integrable h u t
  have hj : Integrable (F ∘ siteLaunch u p ∘ Y) P := (hf.after u p).test.integrable h u t
  obtain ⟨hd,he⟩ := cost_mean h hα u t p.1
  change 0 ≤ (∫ ω, (F ∘ siteLaunch u p ∘ Y) ω ∂P) - (∫ ω, (F ∘ Y) ω ∂P) ∧ _
  constructor
  · exact sub_nonneg.mpr (integral_mono hi hj fun ω => hf.mono (launch_increases _ _ _))
  · change (∫ ω, (F ∘ siteLaunch u p ∘ Y) ω ∂P) - (∫ ω, (F ∘ Y) ω ∂P) ≤ _
    rw [← integral_sub hj hi]
    refine (integral_mono (hj.sub hi) hd ?_).trans he
    intro ω
    have hg : F (siteLaunch u p (Y ω)) ≤ F (fun i => Y ω i + D ω) :=
      hf.mono (launch_cost (X ω) u t p)
    rw [hf.add_const] at hg
    exact sub_le_iff_le_add'.mpr hg

end TetrominoDeposition.Cell
