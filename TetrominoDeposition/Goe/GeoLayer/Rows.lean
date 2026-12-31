/- Le Chen. Geometric layers, L1 for T:goe-flat. Adapted from Goe/ExpRowsProof.lean and, for
`split_preserving` and `join_preserving`, Goe/ExpLayerProof.lean, retaining ExpLayer's row
conventions. -/
module

public import TetrominoDeposition.Goe.GeoLayer.Laws

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory
open TetrominoDeposition.Goe.ExpLayer

namespace TetrominoDeposition.Goe.Geo

namespace Layer

lemma split_preserving {a b : ℝ} (hR : EdgeRatios a b) :
    MeasurePreserving split ((geoLaw a).prod (geoLaw b))
      ((geoStep a b).prod (geoLaw (1/2))) := ⟨split_measurable, geoSplit a b hR⟩

lemma join_preserving {a b : ℝ} (hR : EdgeRatios a b) :
    MeasurePreserving join ((geoStep a b).prod (geoLaw (1/2)))
      ((geoLaw a).prod (geoLaw b)) := by
  refine ⟨join_measurable, ?_⟩
  rw [← (split_preserving hR).map_eq, Measure.map_map join_measurable split_measurable]
  have : join ∘ split = id := funext join_split
  rw [this, Measure.map_id]

variable {Ω R : Type} [MeasurableSpace Ω] {P : Measure Ω} {κ : R → Measure ℝ}
  [∀ r, IsProbabilityMeasure (κ r)] {W E : Ω → ℤ → ℝ} {Z : Ω → R → ℝ}

/-- The edge differences of a layer on a stationary row. -/
lemma edges {a b : ℝ} (hR : EdgeRatios a b)
    (h : Joint P (geoStep a b) (geoLaw (1 / 2)) κ (fun ω => diff (W ω)) E Z) :
    Joint P (geoLaw a) (geoLaw b) κ (fun ω i => up (W ω) (E ω) i - W ω i)
      (fun ω i => up (W ω) (E ω) i - W ω (i + 1)) Z := by
  have := geoLaw_prob hR.1.le hR.2.1
  have := geoLaw_prob hR.2.2.1.le hR.2.2.2.1
  have := fair_prob
  have := geoStep_prob hR
  convert h.map (join_preserving hR) using 1
  · funext ω i
    simp only [up, join, diff]
    rcases le_total (W ω i) (W ω (i + 1)) with g | g
    · rw [max_eq_right g, max_eq_right (sub_nonneg.2 g)]; ring
    · rw [max_eq_left g, max_eq_left (sub_nonpos.2 g)]; ring
  · funext ω i
    simp only [up, join, diff]
    rcases le_total (W ω i) (W ω (i + 1)) with g | g
    · rw [max_eq_right g, max_eq_right (by linarith)]; ring
    · rw [max_eq_left g, max_eq_left (by linarith)]; ring

/-- One layer keeps the joint law, with its reverse weights in place of its weights. -/
lemma layer {a b : ℝ} (hR : EdgeRatios a b)
    (h : Joint P (geoStep a b) (geoLaw (1 / 2)) κ (fun ω => diff (W ω)) E Z) :
    Joint P (geoStep a b) (geoLaw (1 / 2)) κ (fun ω => diff (up (W ω) (E ω)))
      (fun ω => back (W ω) (E ω)) Z := by
  have := geoLaw_prob hR.1.le hR.2.1
  have := geoLaw_prob hR.2.2.1.le hR.2.2.2.1
  have := fair_prob
  have := geoStep_prob hR
  convert (((edges hR h).shift 1 0).map (split_preserving hR)).shift 0 (-1) using 1
  · funext ω i
    simp only [split, diff, add_zero]
    ring
  · funext ω i
    simp only [split, back, neg_add_cancel_right, add_zero]
    rw [show i + -1 = i - 1 by ring, min_sub_sub_right]

end Layer

theorem geoRegroup : GeoRegroup := by
  intro a b hR Ω _ P _ W E h
  have := geoLaw_prob hR.1.le hR.2.1
  have := geoLaw_prob hR.2.2.1.le hR.2.2.2.1
  have := fair_prob
  have := geoStep_prob hR
  have (e : Empty) : IsProbabilityMeasure (e.elim : Measure ℝ) := e.elim
  exact ⟨rows_of_joint (Layer.edges hR (joint_of_rows h)),
    rows_of_joint (Layer.layer hR (joint_of_rows h))⟩

end TetrominoDeposition.Goe.Geo
