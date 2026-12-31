/-
Le Chen. Truncation of a negative deviation by its second moment. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.ShortfallTarget
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Cell

open Graphical

namespace Shortfall

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y U : Ω → ℝ} {b c C v δ K ρ d : ℝ} {n : ℕ}

lemma truncate (hi : Integrable Y P) (hm : (∫ ω, Y ω ∂P) ≤ v)
    (hj : Integrable (fun ω => (Y ω-v)^2) P) (hd : 0 < d) (hK : 0 < K) :
    (∫ ω, |Y ω - ∫ w, Y w ∂P| ∂P) ≤
      2*d + P.real {ω | Y ω < v-d} * (2*K) + 2/K * ∫ ω, (Y ω-v)^2 ∂P := by
  let m := ∫ ω, Y ω ∂P
  let E := {ω | Y ω < v-d}
  have he : NullMeasurableSet E P := nullMeasurableSet_lt hi.aemeasurable aemeasurable_const
  have h₁ : Integrable (fun ω => Y ω - m) P := hi.sub (integrable_const _)
  have h₂ : Integrable (fun ω => Y ω - m + 2*d) P := h₁.add (integrable_const _)
  have h₃ : Integrable (E.indicator fun _ => 2*K) P := (integrable_const _).indicator₀ he
  have h₄ := hj.const_mul (2/K)
  have bound (ω : Ω) : |Y ω - m| ≤
      Y ω - m + 2*d + E.indicator (fun _ => 2*K) ω + 2/K * (Y ω-v)^2 := by
    have hs : 0 ≤ 2/K * (Y ω-v)^2 := by positivity
    change m ≤ v at hm
    by_cases h : ω ∈ E
    · rw [indicator_of_mem h]
      have hu : 2 * (v-Y ω-K) ≤ 2/K * (Y ω-v)^2 := by
        rw [div_mul_eq_mul_div,le_div_iff₀ hK]
        nlinarith [sq_nonneg (Y ω-v+K),sq_nonneg (Y ω-v)]
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · rw [indicator_of_notMem h]
      have ht : v-d ≤ Y ω := le_of_not_gt h
      exact abs_le.mpr ⟨by linarith,by linarith⟩
  have h₅ : Integrable (fun ω => Y ω - m + 2*d + E.indicator (fun _ => 2*K) ω) P := h₂.add h₃
  have ht : (∫ ω, |Y ω - m| ∂P) ≤
      ∫ ω, Y ω - m + 2*d + E.indicator (fun _ => 2*K) ω + 2/K * (Y ω-v)^2 ∂P :=
    integral_mono h₁.abs (h₅.add h₄) bound
  rw [integral_add h₅ h₄,integral_add h₂ h₃,
    integral_add h₁ (integrable_const (2*d)),integral_sub hi (integrable_const m),
    integral_const,integral_const,probReal_univ,one_smul,one_smul,
    integral_indicator₀ he,setIntegral_const,smul_eq_mul,integral_const_mul] at ht
  simpa only [m,E,sub_self,zero_add] using ht

end Shortfall

end TetrominoDeposition.Cell
