/-
Le Chen. Book, Chapter 4. For the two score directions and the tie rule.
-/
module

public import TetrominoDeposition.Cell.DepthClosure
public import TetrominoDeposition.Cell.ScoreChoices
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}

lemma full_depth (h : Clocks P N) (z : ℤ) (w : Window) (side : EndFixed) :
    DepthLaw P (fun ω => seek side (N ω) outputs inputs w.val.1 w.val.2 z)
      (24 * ((w.val.2 : ℝ) - w.val.1)) := by
  have hD := (twoSearches.2 Ω P N h).1 side outputs inputs w.val.1 w.val.2 w.property z
  rw [show outputs.card = 4 by decide,show inputs.card = 6 by decide] at hD
  norm_num at hD
  exact hD

/-- Integrate any nonnegative observable controlled by the same search. -/
lemma depth_domination (h : Clocks P N) (z : ℤ) (w : Window) (side : EndFixed)
    {X : Ω → ℝ} {c : ℝ} (hc : 0 ≤ c) (hm : AEMeasurable X P)
    (hb : ∀ᵐ ω ∂P, 0 ≤ X ω ∧ X ω ≤ 4 * c * (scoreDepth (N ω) z w side : ℝ)) :
    Integrable X P ∧ 0 ≤ (∫ ω, X ω ∂P) ∧
      (∫ ω, X ω ∂P) ≤ 96 * Real.exp 1 * c * ((w.val.2 : ℝ) - w.val.1) := by
  let D (ω : Ω) := (scoreDepth (N ω) z w side : ℝ)
  have hD := (full_depth h z w side).2.2
  have hi : Integrable (fun ω => 4 * c * D ω) P := hD.1.const_mul _
  have hx : Integrable X P := by
    apply hi.mono' hm.aestronglyMeasurable
    filter_upwards [hb] with ω hw
    rw [Real.norm_of_nonneg hw.1]
    exact hw.2
  refine ⟨hx,integral_nonneg_of_ae (hb.mono fun _ h => h.1),?_⟩
  refine (integral_mono_ae hx hi (hb.mono fun _ h => h.2)).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hD.2.1 (show 0 ≤ 4 * c by positivity)).trans ?_
  exact le_of_eq (by ring)

end TetrominoDeposition.Cell
