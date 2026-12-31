/-
Le Chen. The second moment on a translated test interval and the first moment at a prescribed
endpoint. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.RiseCover
public import TetrominoDeposition.Ages.ScoreLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Ages.Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] (X : Diagram Ω)
  {η u r l H N p : ℝ}

lemma rise_tail (h : LineInput.{v}) (ht : X.TestAt η u r l H)
    (hH : 0 < H) (hN : 0 < N) (a : ℝ) (x : ℤ) :
    X.law.real {ω | ∃ z : ℤ, |(z:ℝ)| ≤ H/l ∧
      r * X.speed u + N*H/2 < X.score a r u (z+x) ω} ≤ 4/N^2 := by
  let E := {S : ℝ → ℝ → ℤ → ℝ | ∃ z : ℤ, |(z:ℝ)| ≤ H/l ∧
    r * X.speed u + N*H/2 < S r u z}
  have hm : MeasurableSet E := by
    simp only [E, ofPred_exists, ofPred_and]
    exact MeasurableSet.iUnion fun z => (MeasurableSet.const _).inter
      (measurableSet_lt measurable_const measurable_id.eval.eval.eval)
  have he := (X.score_field_law h a x).measure_mem_eq hm
  change X.law.real ((fun ω (p w : ℝ) (z : ℤ) => X.score a p w (z+x) ω) ⁻¹' E) ≤ _
  rw [measureReal_def, he, ← measureReal_def]
  have htail : X.law.real {ω | (N*H/2)^2 ≤ (X.rise u r (H/l) ω)^2} ≤ 4/N^2 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (N*H/2)^2)
    refine (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
      ht.2.1 _).trans (ht.2.2.1.trans_eq ?_)
    field_simp
    norm_num
  refine (measureReal_mono ?_).trans htail
  rintro ω ⟨z,hz,he'⟩
  exact pow_le_pow_left₀ (by positivity : 0 ≤ N*H/2)
    (le_trans (by linarith only [he']) (X.score_le_rise u r hz ω)) 2

/-- This single endpoint estimate holds at every fixed duration in the test. -/
lemma shortfall_tail (h : LineInput.{v}) (ht : X.TestAt η u r l H)
    (hH : 0 < H) (hN : 0 < N) (hp : p ∈ Icc 0 r) (a : ℝ) (y : ℤ) :
    X.law.real {ω | X.score a p u y ω < p * X.speed u - N*H/2} ≤ 2/N := by
  let F := fun t : ℝ => |t - p * X.speed u|
  have hm : Measurable F := continuous_abs.measurable.comp (measurable_id.sub measurable_const)
  have he := ((X.score_law h a p u y).comp hm).integral_eq
  have hi : Integrable (F ∘ X.score a p u y) X.law :=
    ((X.score_integrable h a p u y).sub (integrable_const _)).abs
  have htail : X.law.real {ω | N*H/2 ≤ F (X.score a p u y ω)} ≤ 2/N := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < N*H/2)
    refine (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
      hi _).trans (he.le.trans ((ht.1 p hp).trans_eq ?_))
    field_simp
  refine (measureReal_mono ?_).trans htail
  intro ω hω
  change X.score a p u y ω < p * X.speed u - N*H/2 at hω
  exact le_trans (by linarith only [hω]) (neg_le_abs (X.score a p u y ω - p * X.speed u))

end TetrominoDeposition.Ages.Diagram
