/-
Le Chen. Finite-time bias for one cell on the line. Book, Chapters 4 and 14.
-/
module

public import TetrominoDeposition.Cell.JoinMoment
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval} {M : Ω → Marks}
  {u U θ D : ℝ} {z : ℤ} {s t : Time}

lemma join_exp_mean (h : MarkedClocks α P N B) (ha : 0 < (α:ℝ))
    (hu : |u| ≤ U) (hθ : 0 ≤ θ) (hi : θ ≤ 1/(2*gainBound α U))
    (z : ℤ) (t : Time) :
    let M := marks ∘ B
    let m := cellMean P N M u z t
    (∫ ω, Real.exp (θ * (joinedGain N M u z t ω - m)) ∂P) ≤
      (2*(96*Real.exp 1 * t)+1) * Real.exp (gainBound α U^2 * θ^2 * t) := by
  intro M m
  have hf (j : ℤ) := field_exp h ha hu (show |θ| ≤ _ by rwa [abs_of_nonneg hθ]) z j t
  obtain ⟨hir,hr⟩ := joinRadius_mean h z t
  refine random_box_exp (F:=incomingField N M u t) (X:=joinedGain N M u z t)
    (m:=m) (z:=z) hθ (Real.exp_pos _).le (fun j => (hf j).1) (fun j => (hf j).2)
    (joinRadius_meas h _ _) hir hr (joinRadius_indep h z u t)
    (join_exp_integrable h hθ u z t m) ?_
  filter_upwards [search_event h.1] with ω hw
  obtain ⟨x,hx,hb⟩ := score_midpoint hw.1 hw.2 (M ω) t u z
  exact ⟨x,hx,sub_le_iff_le_add.mpr hb⟩

lemma doubling_exp (h : MarkedClocks α P N B) (ha : 0 < (α:ℝ))
    (hu : |u| ≤ U) (hθ : 0 ≤ θ) (hi : θ ≤ 1/(2*gainBound α U))
    (z : ℤ) (t : Time) :
    let m := cellMean P N (marks ∘ B) u z
    Real.exp (θ*(m (t+t)-2*m t)) ≤
      (2*(96*Real.exp 1 * t)+1) * Real.exp (gainBound α U^2 * θ^2 * t) := by
  intro m
  obtain ⟨h₁,h₂⟩ := gain_mean h u z t
  have hb := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn
    isClosed_univ (Eventually.of_forall fun _ => mem_univ _)
    ((h₁.sub (integrable_const (m t))).const_mul θ) (join_exp_integrable h hθ u z t _)
  simp only [Pi.sub_apply,integral_const_mul,integral_sub h₁ (integrable_const _),h₂,
    integral_const,probReal_univ,one_smul] at hb
  rw [show m (t+t)-2*m t = m (t+t)-m t-m t by ring]
  exact hb.trans (join_exp_mean h ha hu hθ hi z t)

end TetrominoDeposition.Cell
