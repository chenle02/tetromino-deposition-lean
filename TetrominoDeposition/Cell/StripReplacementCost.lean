/-
Le Chen. Square cost split at the change threshold. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripReplacementExcess

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripReplacement

lemma cost {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} {M R π C S p : ℝ} (hm : Measurable Y) (hy : MemLp Y 2 P)
    (hx : excessMoments P Y M R π C S) (hp : P.real {x | Y x ≠ 0} ≤ p) :
    (∫ x, Y x ^ 2 ∂P) ≤ p * M^2 + C*R^(-(8000:ℝ))*S^2*π := by
  let A := {x | Y x ≠ 0}
  let E := {x | M < |Y x|}
  have ha : MeasurableSet A := (measurableSet_eq_fun hm measurable_const).compl
  have he : MeasurableSet E := measurableSet_lt measurable_const (by fun_prop)
  have h₂ : Integrable (fun x => Y x ^ 2) P :=
    (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hy
  have h : (∫ x, Y x ^ 2 ∂P) ≤
      ∫ x, A.indicator (fun _ => M^2) x + E.indicator (fun y => Y y ^ 2) x ∂P := by
    refine integral_mono h₂ (((integrable_const _).indicator ha).add (h₂.indicator he)) ?_
    intro x
    change Y x ^ 2 ≤ A.indicator (fun _ => M^2) x + E.indicator (fun y => Y y ^ 2) x
    by_cases hz : Y x = 0
    · simp [A,indicator,hz]
    rw [indicator_of_mem (show x ∈ A from hz)]
    by_cases hε : x ∈ E
    · rw [indicator_of_mem hε]
      exact le_add_of_nonneg_left (sq_nonneg M)
    rw [indicator_of_notMem hε,add_zero]
    have hl : |Y x| ≤ M := le_of_not_gt hε
    exact (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) hl 2)
  rw [integral_add ((integrable_const _).indicator ha) (h₂.indicator he),
    integral_indicator ha, integral_indicator he, setIntegral_const, smul_eq_mul] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_right hp (sq_nonneg M)) hx.2.1)

end StripReplacement

end TetrominoDeposition.Cell
