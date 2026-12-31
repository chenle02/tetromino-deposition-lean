/-
Copyright (c) 2026 Le Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Le Chen
-/
/-
Local port from Le Chen’s airy1-gumbel-lean, 3ede111e78e8b55f663a308de0329c5fede96eae,
contrib/Airy1GumbelContrib/FddMeasure/AiryExtendedPath.lean. Imports adapted to the Lean
4.37.1 module system. See PORT-NOTES.md and NOTICE.md. Only the rank and row estimates (59–73)
are needed. The kernel and weights are in FlatAiryDefs.
-/
module

public import TetrominoDeposition.Goe.FlatAiryDefs
public import Mathlib.MeasureTheory.Integral.Prod
public import TetrominoDeposition.Goe.Airy1GumbelContrib.FddMeasure.FredholmSeries
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace AiryFdd

/-- Time ranks strictly increase along the observation times. -/
theorem airyTimeRank_lt_of_lt (I : Finset ℝ) {i j : I} (hij : (i : ℝ) < (j : ℝ)) :
    airyTimeRank I i < airyTimeRank I j := by
  unfold airyTimeRank
  apply Finset.card_lt_card
  refine lt_of_le_of_ne ?_ ?_
  · intro u hu
    obtain ⟨huI, hui⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨huI, hui.trans hij⟩
  · intro heq
    have hi : (i : ℝ) ∈ I.filter (fun u => u < (j : ℝ)) :=
      Finset.mem_filter.mpr ⟨i.property, hij⟩
    rw [← heq] at hi
    exact (lt_irrefl (i : ℝ)) (Finset.mem_filter.mp hi).2

/-- A polynomial in a nonnegative variable is bounded after multiplication by its
decaying exponential. -/
theorem add_one_pow_mul_exp_neg_le (m : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    (1 + y) ^ m * Real.exp (-y) ≤ (m.factorial : ℝ) * Real.exp 1 := by
  have hm : 0 < (m.factorial : ℝ) := by positivity
  have h := Real.pow_div_factorial_le_exp (1 + y) (by positivity) m
  have hb := (div_le_iff₀ hm).mp h
  calc
    (1 + y) ^ m * Real.exp (-y) ≤
        (Real.exp (1 + y) * m.factorial) * Real.exp (-y) :=
      mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
    _ = (m.factorial : ℝ) * Real.exp 1 := by
      rw [mul_comm (Real.exp (1 + y)), mul_assoc, ← Real.exp_add]
      congr 2
      ring

/-- The row weight is integrable over the tagged space. -/
theorem integrable_airySite_row_weight (I : Finset ℝ) :
    Integrable (fun p : I × ℝ => (1 + p.2 ^ 2)⁻¹) (airySiteMeasure I) := by
  unfold airySiteMeasure
  have h : Integrable (fun _ : I => (1 : ℝ)) Measure.count := integrable_const _
  simpa only [one_mul] using h.mul_prod integrable_inv_one_add_sq

end AiryFdd
