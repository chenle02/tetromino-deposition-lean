/-
Le Chen. Local observations of one-cell scores on the line. Book, Chapter 14, physical clock.
-/
module

public import TetrominoDeposition.Cell.FixedObservation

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

def jumpCost (X : ScoreField) (w : Window) (u : ℝ) (i : ℤ) :=
  1 + |bond X w u i| + |bond X w u (i-1)|

lemma launch_cost (X : ScoreField) (u t : ℝ) (p : Tag) :
    let f := sampleProfile u t X
    siteLaunch u p f ≤ fun i => f i + jumpCost X (initialWindow t.toNNReal) u p.1 := by
  let f := sampleProfile u t X
  let w := initialWindow t.toNNReal
  have hpos : 1 ≤ jumpCost X w u p.1 := by
    unfold jumpCost
    linarith [abs_nonneg (bond X w u p.1),abs_nonneg (bond X w u (p.1-1))]
  intro _ i
  change siteLaunch u p f i ≤ f i + jumpCost X w u p.1
  by_cases hi : i = p.1
  · rw [hi,at_site]
    have hr : f (p.1+1) + u - f p.1 = bond X w u p.1 := by
      simp only [f,sampleProfile,w,bond]; ring
    have hl : f (p.1-1) - u - f p.1 = -bond X w u (p.1-1) := by
      simp only [f,sampleProfile,w,bond,sub_add_cancel]; ring
    split
    · refine max_le (by linarith) (max_le ?_ ?_)
      · unfold jumpCost
        linarith [le_abs_self (bond X w u p.1),abs_nonneg (bond X w u (p.1-1))]
      · unfold jumpCost
        linarith [neg_le_abs (bond X w u (p.1-1)),abs_nonneg (bond X w u p.1)]
    · linarith
  · rw [off_site hi]
    linarith

lemma cost_mean (h : MarkedClocks α P N B) (hα : 0 < (α:ℝ)) (u t : ℝ) (i : ℤ) :
    let X := sampleScores N (marks ∘ B)
    let D := fun ω => jumpCost (X ω) (initialWindow t.toNNReal) u i
    Integrable D P ∧ (∫ ω, D ω ∂P) ≤ 1 + 2 * (bondCost α + |u|) := by
  let D := fun j ω => |bond (sampleScores N (marks ∘ B) ω) (initialWindow t.toNNReal) u j|
  have hi (j) : Integrable (D j) P := (bond_int (cell_inputs h) _ _ _).abs
  have hb (j) : (∫ ω, D j ω ∂P) ≤ bondCost α + |u| :=
    bond_cost (cell_inputs h) hα _ _ _
  have hh : Integrable (fun ω => 1 + D i ω) P := (integrable_const _).add (hi _)
  refine ⟨hh.add (hi _),?_⟩
  change (∫ ω, 1 + D i ω + D (i-1) ω ∂P) ≤ _
  rw [integral_add hh (hi _),integral_add (integrable_const _) (hi _),
    integral_const,probReal_univ,one_smul]
  linarith [hb i,hb (i-1)]

end TetrominoDeposition.Cell
