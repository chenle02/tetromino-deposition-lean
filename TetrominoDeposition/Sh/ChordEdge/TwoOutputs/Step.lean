/- Le Chen. P:sh-chord B4. One step of the two-output estimate at a fixed old age. -/
module

public import TetrominoDeposition.Sh.ChordEdge.TwoOutputs.StepGap

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Function
open scoped Classical NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.TwoOutputs

open Graphical Cell

/-- Any integrable lower estimate for the updated state can be used.
The charge for each output is its mean shortfall after the cut. -/
theorem step {μ : Measure Mark} [IsProbabilityMeasure μ] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts}
    {B : Ω → Marks} {s r M v ε : ℝ} {χ : Counts × Marks → ℤ × ℤ}
    (hμ : 0 < chordClock μ) (hc : Inputs μ P N B) (hs : 0 ≤ s) (hr : 0 < r)
    (hM : 0 < M) (hw : NearAt μ P N B v M r ε χ) (i j : ℤ) (x : ℝ)
    (Z : Ω → ℝ) (hi : Integrable Z P)
    (hz : ∀ᵐ ω ∂P, Z ω ≤ diff μ P N B M s (i + offset μ N B χ r i ω)
      (j + offset μ N B χ r j ω) (x + (prize μ N B χ r j ω - prize μ N B χ r i ω)/M)) :
    (∫ ω, Z ω ∂P) ≤ diff μ P N B M (s+r) i j x +
      2 * ((avg μ P N B (s+r) - avg μ P N B s - (r*v - ε*M))/M) := by
  obtain ⟨h₁,hu⟩ := Step.comparison hμ hc hs hr hw i
  obtain ⟨h₂,hv⟩ := Step.comparison hμ hc hs hr hw j
  refine (Step.lower hc hw i j x Z hi hz h₁ h₂).trans
    ((Step.upper hM x (age_int hc _ i) (age_int hc _ j) h₁ h₂ hu hv).trans ?_)
  rw [age_same hc (s+r) i,age_same hc (s+r) j,← mul_div_assoc]
  refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ hM.le)
  linarith only [Step.mean hc hw i h₁,Step.mean hc hw j h₂]

end TetrominoDeposition.Sh.ChordEdge.TwoOutputs
