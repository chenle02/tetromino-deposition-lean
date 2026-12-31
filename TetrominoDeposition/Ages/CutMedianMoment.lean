/-
Le Chen. Controlling the first moment off a small exceptional set. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.CutMedianPick
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Ages.Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {f g : Ω → ℝ} {B s R : ℝ}

/-- Integrate a quadratic bound on the exceptional event.
A measurable cover suffices even when the event itself is only null measurable. -/
lemma cut_median_moment (hf : Integrable f P) (hg : Integrable g P)
    (hb : ∀ ω, (f ω)^2 ≤ g ω) (hi : (∫ ω, g ω ∂P) ≤ 10*B^2)
    (hB : 0 < B) (hs : 0 < s) (hr : 0 ≤ R)
    (hp : P.real {ω | R < f ω} ≤ 4*s^2) :
    (∫ ω, f ω ∂P) ≤ R + 7*B*s := by
  let E := toMeasurable P {ω | R < f ω}
  have he : MeasurableSet E := measurableSet_toMeasurable _ _
  have he' : P.real E ≤ 4*s^2 := by
    rw [measureReal_def,show P E = P {ω | R < f ω} from measure_toMeasurable _]
    exact hp
  have hi₁ : Integrable (fun ω => 2*B*s*R + s^2*g ω) P :=
    (integrable_const _).add (hg.const_mul _)
  have hi₂ : Integrable (E.indicator (fun _ => B^2)) P := (integrable_const _).indicator he
  have h : (∫ ω, 2*B*s*f ω ∂P) ≤
      ∫ ω, 2*B*s*R + s^2*g ω + E.indicator (fun _ => B^2) ω ∂P := by
    refine integral_mono (hf.const_mul _) (hi₁.add hi₂) ?_
    intro ω
    change 2*B*s*f ω ≤ 2*B*s*R + s^2*g ω + E.indicator (fun _ => B^2) ω
    by_cases hω : ω ∈ E
    · rw [indicator_of_mem hω]
      linarith only [sq_nonneg (s*f ω - B),mul_le_mul_of_nonneg_left (hb ω) (sq_nonneg s),
        show 0 ≤ 2*B*s*R by positivity]
    rw [indicator_of_notMem hω,add_zero]
    have hle : f ω ≤ R := le_of_not_gt fun h' => hω (subset_toMeasurable P _ h')
    exact (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2*B*s)).trans
      (le_add_of_nonneg_right (mul_nonneg (sq_nonneg s) ((sq_nonneg _).trans (hb ω))))
  rw [integral_const_mul,integral_add hi₁ hi₂,
    integral_add (integrable_const _) (hg.const_mul _),integral_const,probReal_univ,
    one_smul,integral_const_mul,integral_indicator_const _ he,smul_eq_mul] at h
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*B*s)
  linarith only [h,mul_le_mul_of_nonneg_left hi (sq_nonneg s),
    mul_le_mul_of_nonneg_right he' (sq_nonneg B)]

end TetrominoDeposition.Ages.Diagram
