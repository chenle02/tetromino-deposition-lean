/-
Le Chen. A small exceptional probability and a fourth moment bound control the second moment.
Book, Chapter 14.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Ages.Diagram

variable {ε H F D : ℝ}

/-- H is the cutoff for the square divided by D². -/
lemma rise_small_params (hF : 0 ≤ F) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ H : ℝ, 0 < H ∧ ε^2 + ε*H + F/H ≤ 1/64 := by
  let H := 256*F + 1
  have hH : 1 ≤ H := le_add_of_nonneg_left (by positivity)
  have hp := zero_lt_one.trans_le hH
  let ε := (1/256)/H
  have he : 0 < ε := div_pos (by norm_num) hp
  have heH : ε*H = 1/256 := div_mul_cancel₀ _ hp.ne'
  have he' : ε ≤ 1/256 := le_trans (le_mul_of_one_le_right he.le hH) heH.le
  have hε : ε^2 ≤ 1/256 := by
    rw [sq]
    exact (mul_le_of_le_one_right he.le (he'.trans (by norm_num))).trans he'
  have hFH : F/H ≤ 1/256 := (div_le_iff₀ hp).mpr (by unfold H; linarith)
  exact ⟨ε, he, H, hp, by linarith only [hε, heH, hFH]⟩

lemma rise_small_square {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : AEMeasurable f P) (hn : ∀ ω, 0 ≤ f ω)
    (hi : Integrable (fun ω => f ω ^ 2) P) (hj : Integrable (fun ω => f ω ^ 4) P)
    (h₄ : (∫ ω, f ω ^ 4 ∂P) ≤ F*D^4)
    (hD : 0 < D) (hH : 0 < H) (hk : ε^2 + ε*H + F/H ≤ 1/64)
    (hp : P.real {ω | ε*D < f ω} ≤ ε) :
    Real.sqrt (∫ ω, f ω ^ 2 ∂P) ≤ D/8 := by
  let A := {ω | ε*D < f ω}
  let T := H*D^2
  have ht : 0 < T := mul_pos hH (pow_pos hD _)
  have hm : NullMeasurableSet A P := hf.nullMeasurableSet_preimage measurableSet_Ioi
  have hi' := (integrable_const T).indicator₀ hm
  have hj' := hj.div_const T
  have hpart : Integrable (fun ω => (ε*D)^2 + A.indicator (fun _ => T) ω) P :=
    (integrable_const _).add hi'
  have hu : (∫ ω, f ω ^ 2 ∂P) ≤
      (∫ ω, (ε*D)^2 + A.indicator (fun _ => T) ω + f ω ^ 4 / T ∂P) := by
    apply integral_mono hi (hpart.add hj')
    intro ω
    change f ω ^ 2 ≤ (ε*D)^2 + A.indicator (fun _ => T) ω + f ω ^ 4 / T
    by_cases ha : ε*D < f ω
    · rw [indicator_of_mem (show ω ∈ A from ha)]
      rcases le_total (f ω ^ 2) T with h | h
      · exact (h.trans (le_add_of_nonneg_left (sq_nonneg _))).trans
          (le_add_of_nonneg_right (by positivity))
      have hd : f ω ^ 2 ≤ f ω ^ 4 / T := (le_div_iff₀ ht).mpr
        (by linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (f ω))])
      exact hd.trans (le_add_of_nonneg_left (add_nonneg (sq_nonneg _) ht.le))
    · rw [indicator_of_notMem (show ω ∉ A from ha), add_zero]
      exact (pow_le_pow_left₀ (hn ω) (not_lt.mp ha) 2).trans
        (le_add_of_nonneg_right (by positivity))
  rw [integral_add hpart hj', integral_add (integrable_const _) hi',
    integral_const, probReal_univ, one_smul, integral_indicator₀ hm, setIntegral_const,
    smul_eq_mul, integral_div] at hu
  have hd : (∫ ω, f ω ^ 4 ∂P) / T ≤ F/H*D^2 := by
    rw [div_le_iff₀ ht]
    refine h₄.trans_eq ?_
    unfold T
    field_simp
  have hm' := mul_le_mul_of_nonneg_right (show P.real A ≤ ε from hp) ht.le
  refine Real.sqrt_le_iff.mpr ⟨by positivity, hu.trans ?_⟩
  unfold T at hd hm' ⊢
  linarith only [hd, hm', mul_le_mul_of_nonneg_right hk (sq_nonneg D)]

end TetrominoDeposition.Ages.Diagram
