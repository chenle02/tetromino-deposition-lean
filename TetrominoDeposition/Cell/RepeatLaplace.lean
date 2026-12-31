/-
Le Chen. Repeated launches on the chosen path and a common ancestor. Book, Chapters 13, 14 and
15. Physical units, fixed positive sticky fraction. For the changes to the acceleration and
assigned gaps.
-/
module

public import TetrominoDeposition.Cell.RepeatExperiment

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Retention

variable {O D : ParentHistory} {n : Counts} {z : Slot} {l : List Slot}
  {r T v : Time} {i : ℤ} {w : Set Time} {u : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B R : Ω → Bits} {α β δ : unitInterval}

lemma repeat_integral (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (δ : unitInterval) (O : ParentHistory) (r T : Time) (l : List Slot) :
    (∫ p, repeatSample N B R O r T l p ∂P.prod (coinLaw δ)) =
      ∫ ω, ∫ m : ThreeMarks, Real.exp (-(repeats O (withMarks (N ω) m) m.2 r T l : ℝ))
        ∂threeLaw α β δ ∂P := by
  have h₁ := repeats_input h hr δ
  have h₂ := proposal_sample h β δ
  have : IsFiniteMeasure ((historyLaw (P.map N) α β).prod (coinLaw δ)) := by
    rw [← h₁.map_eq]; infer_instance
  have hi := h₂.hasLaw.integrable_comp (gapLaplace_int _ O r T l)
  have hm := (gapLaplace_meas O r T l).aestronglyMeasurable
    (μ:=(historyLaw (P.map N) α β).prod (coinLaw δ))
  exact (h₁.hasLaw.integral_comp hm).trans
    ((h₂.hasLaw.integral_comp hm).symm.trans (integral_prod _ hi))

lemma gapOrder.laplace_bound (g : gapOrder O r T l) (ha : 0 < α)
    (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (ho : allowedMarks α β O) (hb : β = 0 ∨ (β:ℝ) = 1/2) (δ : unitInterval) :
    (∫ p, repeatSample N B R O r T l p ∂P.prod (coinLaw δ)) ≤
      Real.exp (((lastVisit O r T l - r : Time) : ℝ)*(gapFactor α δ-1)) := by
  rw [repeat_integral h hr,← g.expectation h]
  have h₁ := proposal_sample h β δ
  have : IsFiniteMeasure ((historyLaw (P.map N) α β).prod (coinLaw δ)) := by
    rw [← h₁.map_eq]; infer_instance
  have hi := h₁.hasLaw.integrable_comp (gapLaplace_int _ O r T l)
  have hq := gapFactor_bounds ha δ
  have hj : Integrable (fun ω => gapFactor α δ ^ gapCount O r T l (N ω)) P := by
    refine (integrable_const (1:ℝ)).mono'
      ((measurable_of_countable (fun j : ℕ => gapFactor α δ ^ j)).comp
        ((gapCount_meas _ _ _ _).comp h.1.1)).aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hq.1 _)]
    exact pow_le_one₀ hq.1 hq.2
  exact integral_mono_ae hi.integral_prod_left hj
    ((depth_and_good h.1).2.mono fun _ hn => g.laplace ho hb δ hn.1)

end TetrominoDeposition.Cell
