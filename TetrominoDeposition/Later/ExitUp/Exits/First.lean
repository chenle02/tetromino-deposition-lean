/-
Le Chen. T:exit-up. The first physical hit on a compact interval
protected against the lower exit. See also Ages/GapHitsFirst for first_level.
-/
module

public import TetrominoDeposition.Later.ExitUp.Exits.Inverse
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Later.Crossover.Parts.Exits

open Graphical (Time)

variable {V : unitInterval → Time → ℝ} {U : Time → ℝ} {ε : ℝ}

lemma first_physical {F : Time → ℝ} {T : Time} (h : Continuous (varianceRatio F))
    (he : 0 < ε) (upper : 1 + ε ≤ varianceRatio F T)
    (protect : ∀ u ≤ T, 1 - ε < varianceRatio F u) :
    ∃ t : Time, 0 < t ∧ t ≤ T ∧ bandExit F ε = (t : ℝ≥0∞) ∧ varianceRatio F t = 1 + ε := by
  have low : varianceRatio F 0 < 1 + ε := by rw [origin]; exact lt_add_of_pos_right _ he
  have hit (u : Time) (hu : 1 + ε ≤ varianceRatio F u) :=
    intermediate_value_Icc (show (0 : Time) ≤ u from bot_le) h.continuousOn
      (show 1+ε ∈ Icc (varianceRatio F 0) (varianceRatio F u) from ⟨low.le,hu⟩)
  have hc : IsCompact {u ∈ Icc 0 T | varianceRatio F u = 1 + ε} :=
    isCompact_Icc.of_isClosed_subset
      (isClosed_Icc.isClosed_eq h.continuousOn continuousOn_const) (fun _ hu => hu.1)
  obtain ⟨v,hv,ev⟩ := hit T upper
  obtain ⟨t,⟨ht,et⟩,least⟩ := hc.exists_isLeast ⟨v,hv,ev⟩
  have pos : 0 < t := ht.1.lt_of_ne fun e => low.ne ((congrArg (varianceRatio F) e).trans et)
  refine ⟨t,pos,ht.2,le_antisymm ?_ ?_,et⟩
  · refine sInf_le ⟨t,⟨pos,?_⟩,rfl⟩
    rw [et, add_sub_cancel_left, abs_of_pos he]
  · refine le_sInf ?_
    rintro _ ⟨u,⟨-,hu⟩,rfl⟩
    apply ENNReal.coe_le_coe.mpr
    rcases le_total t u with le | le
    · exact le
    have hut := le.trans ht.2
    have up : 1 + ε ≤ varianceRatio F u := by
      by_contra! lt
      exact (not_lt.mpr hu) (abs_lt.mpr ⟨by linarith [protect u hut], by linarith⟩)
    obtain ⟨w,hw,ew⟩ := hit u up
    exact (least (show w ∈ {x ∈ Icc 0 T | varianceRatio F x = 1+ε} from
      ⟨⟨hw.1,hw.2.trans hut⟩,ew⟩)).trans hw.2

/-- The whole initial interval stays above the lower level. -/
lemma protected_interval (hc : RatioControl V U) (hu : InitialShape U) (he : 0 < ε) :
    ∀ᶠ α in 𝓝[>] (0 : unitInterval),
      ∀ u ≤ exitWindow / unitInterval.toNNReal α, 1 - ε < varianceRatio (V α) u := by
  have near := Metric.tendstoUniformlyOn_iff.mp (hc.2.2.1 exitWindow) ε he
  filter_upwards [near, self_mem_nhdsWithin] with α hα ha
  have hp : 0 < unitInterval.toNNReal α := ha
  intro u h
  have le := (le_div_iff₀ hp).mp h
  have ht := hα (u * unitInterval.toNNReal α) ⟨bot_le,le⟩
  rw [mul_div_cancel_right₀ _ hp.ne', Real.dist_eq] at ht
  linarith only [(abs_lt.mp ht).2, above_one hu le]

/-- An actual first hit, still inside the protected interval. -/
lemma eventual_hit (hc : RatioControl V U) (hu : InitialShape U)
    (he : 0 < ε) (he' : ε ≤ 1/4000) :
    ∀ᶠ α in 𝓝[>] (0 : unitInterval), ∃ t : Time,
      0 < t ∧ t ≤ exitWindow / unitInterval.toNNReal α ∧
      bandExit (V α) ε = (t : ℝ≥0∞) ∧ varianceRatio (V α) t = 1 + ε := by
  have gap := sub_pos.mpr (end_gain hu he')
  have near := Metric.tendstoUniformlyOn_iff.mp (hc.2.2.1 exitWindow) _ gap
  filter_upwards [protected_interval hc hu he, near, self_mem_nhdsWithin] with α safe hα ha
  apply first_physical (hc.2.1 α ha) he _ safe
  have h := hα exitWindow ⟨bot_le,le_rfl⟩
  rw [Real.dist_eq] at h
  linarith only [(abs_lt.mp h).2]

end TetrominoDeposition.Later.Crossover.Parts.Exits
