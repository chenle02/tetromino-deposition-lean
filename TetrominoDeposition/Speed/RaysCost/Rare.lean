/-
Le Chen. Truncation and the contribution of exceptional scores. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.RareMoments
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Function
open scoped Topology

namespace TetrominoDeposition.Speed.RaysCost

lemma truncate (C M : ℝ) {c ε : ℝ} (hc : 0 < c) (he : 0 < ε) :
    ∃ r z : ℝ, 0 < r ∧ 1 ≤ z ∧ C * Real.exp (-c*z) * r + M/r ≤ ε := by
  have ht : Tendsto (fun r : ℝ => M/r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  obtain ⟨r,hr,hm⟩ := ((eventually_gt_atTop 0).and (ht.eventually (gt_mem_nhds he))).exists
  have hl : Tendsto (fun z : ℝ => c*z) atTop atTop := tendsto_id.const_mul_atTop hc
  have hx := Real.tendsto_exp_neg_atTop_nhds_zero.comp hl
  have hy : Tendsto (fun z : ℝ => C * Real.exp (-c*z) * r + M/r) atTop (𝓝 (M/r)) := by
    simpa only [comp_def,neg_mul,mul_zero,zero_mul,zero_add] using
      ((hx.const_mul C).mul_const r).add_const (M/r)
  obtain ⟨z,hz,h⟩ := ((eventually_ge_atTop 1).and (hy.eventually (gt_mem_nhds hm))).exists
  exact ⟨r,z,hr,hz,le_of_lt h⟩

lemma gain_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f g : Ω → ℝ} {M r : ℝ} (hr : 0 < r) (hi : Integrable f P) (hg : Integrable g P)
    (hj : Integrable (fun ω => |f ω| ^ 2) P) (hm : (∫ ω, |f ω| ^ 2 ∂P) ≤ M) :
    (∫ ω, f ω ∂P) + (∫ ω, |f ω| ∂P) ≤
      2 * ((∫ ω, |g ω| ∂P) + (P.real {ω | |g ω| < f ω} * r + M/r)) := by
  let E := {ω | |g ω| < f ω}
  let A := toMeasurable P E
  have ha : MeasurableSet A := measurableSet_toMeasurable P E
  have he : P.real A = P.real E := congrArg ENNReal.toReal (measure_toMeasurable E)
  have hb := Cell.Competition.rare_bound (s := A) hr hi.abs hj hm
  rw [he] at hb
  have h : (∫ ω, f ω + |f ω| ∂P) ≤
      ∫ ω, 2 * (|g ω| + A.indicator (fun ξ => |f ξ|) ω) ∂P := by
    refine integral_mono (hi.add hi.abs) ((hg.abs.add (hi.abs.indicator ha)).const_mul _) ?_
    intro ω
    change f ω + |f ω| ≤ 2 * (|g ω| + A.indicator (fun ξ => |f ξ|) ω)
    by_cases hω : ω ∈ A
    · rw [indicator_of_mem hω]
      linarith only [le_abs_self (f ω), abs_nonneg (g ω)]
    rw [indicator_of_notMem hω, add_zero]
    have hle : f ω ≤ |g ω| := le_of_not_gt fun h' => hω (subset_toMeasurable P E h')
    rcases le_total 0 (f ω) with hpos|hneg
    · rw [abs_of_nonneg hpos]
      linarith only [hle]
    · rw [abs_of_nonpos hneg]
      linarith only [abs_nonneg (g ω)]
  rw [integral_add hi hi.abs, integral_const_mul, integral_add hg.abs (hi.abs.indicator ha),
    integral_indicator ha] at h
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hb) zero_le_two)

end TetrominoDeposition.Speed.RaysCost
