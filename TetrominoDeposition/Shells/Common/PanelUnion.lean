/-
Le Chen. Summing exponential bounds over all displacement records. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Common.PanelScore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Common

open Cell (AxisZ)
open Variables (Scales)

open Diameter (binWeight bin_weight)

private lemma event_union {μ : Measure AxisZ} [IsProbabilityMeasure μ] {ι : Type}
    [Countable ι] (E : ι → Set AxisZ) {c : ℝ} (hc : 0 ≤ c)
    (hs : ∀ s : Finset ι, ∑ j ∈ s, μ.real (E j) ≤ c) :
    μ.real (⋃ j, E j) ≤ c := by
  have h : (∑' j, μ (E j)) ≤ ENNReal.ofReal c := by
    refine CompleteLattice.summable.tsum_le_of_sum_le fun s => ?_
    have hh := ENNReal.ofReal_le_ofReal (hs s)
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => measureReal_nonneg)] at hh
    simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using hh
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((measure_iUnion_le E).trans h)).trans_eq (ENNReal.toReal_ofReal hc)

lemma penalized_union {τ C : ℝ} (ht : 0 < τ) (hc : 0 < C) (A : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {μ : Measure AxisZ} [IsProbabilityMeasure μ]
      (k : ℕ) (E : (Fin k → ℤ) → Set AxisZ),
      (∀ d, μ.real (E d) ≤ ∏ j, binWeight τ C K (d j)) →
      μ.real (⋃ d, E d) ≤ Real.exp (-A*k)*Real.exp (-(k:ℝ)) := by
  obtain ⟨K,hK,hw⟩ := bin_weight ht (mul_pos hc (Real.exp_pos A))
  refine ⟨K,hK,?_⟩
  intro μ _ k E he
  have hs (d : Fin k → ℤ) : μ.real (E d) ≤
      Real.exp (-A*k) * ∏ j, binWeight τ (C * Real.exp A) K (d j) := by
    refine (he d).trans_eq ?_
    have he : Real.exp (-A*k) = ∏ _ : Fin k, Real.exp (-A) := by
      rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_comm (-A),Real.exp_natCast_mul]
    rw [he,← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    unfold binWeight
    rw [Real.exp_neg]
    have h : Real.exp A ≠ 0 := (Real.exp_pos _).ne'
    field_simp
  refine event_union E (by positivity) (fun s => (Finset.sum_le_sum fun d _ => hs d).trans ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hw k s) (Real.exp_pos _).le

end TetrominoDeposition.Shells.Common
