/-
Le Chen. A quadratic allowance on the exceptional set for the limiting gain. Book, Chapter 14.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Ages.Diagram

lemma gap_balance_budget {C ε δ : ℝ} (hC : 0 < C) (he : 0 < ε) (hd : 0 < δ) :
    ∃ η L : ℝ, 0 < η ∧ 0 < L ∧ 3*η*L + C + 3*η*L*(L+ε) ≤ ε*L*δ := by
  let L := 2*C/(ε*δ)
  let η := (ε*δ/2)/(3*(1+L+ε))
  have hL : 0 < L := by unfold L; positivity
  have hm : L*(ε*δ) = 2*C := div_mul_cancel₀ _ (by positivity)
  have hn : η*(3*(1+L+ε)) = ε*δ/2 := div_mul_cancel₀ _ (by positivity)
  exact ⟨η,L,by unfold η; positivity,hL,by linarith only [hm,congrArg (L * ·) hn]⟩

lemma gap_balance_test {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A F : Ω → ℝ} {B ε δ C η L : ℝ} {E : Set Ω}
    (he : 0 < ε) (hL : 0 < L)
    (hk : 3*η*L + C + 3*η*L*(L+ε) ≤ ε*L*δ) (hm : MeasurableSet E)
    (hp : μ.real E ≤ 3*η) (hi : Integrable A μ) (hz : (∫ x, A x ∂μ) = 0)
    (hf : Integrable (fun x => F x ^ 2) μ) (hc : (∫ x, F x ^ 2 ∂μ) ≤ C*B^2) :
    let g := fun x => L*B*A x + 3*η*L*B^2 + F x^2 + E.indicator (fun _ => L*(L+ε)*B^2) x
    Integrable g μ ∧ (∫ x, g x ∂μ) ≤ ε*L*B^2*δ := by
  have h₁ : Integrable (fun x => L*B*A x + 3*η*L*B^2) μ :=
    (hi.const_mul _).add (integrable_const _)
  have h₂ : Integrable (E.indicator (fun _ => L*(L+ε)*B^2)) μ :=
    (integrable_const _).indicator hm
  have h₃ : Integrable (fun x => L*B*A x + 3*η*L*B^2 + F x^2) μ := h₁.add hf
  refine ⟨h₃.add h₂,?_⟩
  dsimp only
  rw [integral_add h₃ h₂,integral_add h₁ hf,
    integral_add (hi.const_mul _) (integrable_const _),integral_const_mul,hz,mul_zero,
    zero_add,integral_const,probReal_univ,one_smul,integral_indicator_const _ hm,smul_eq_mul]
  linarith only [hc,mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ L*(L+ε)*B^2),
    mul_le_mul_of_nonneg_right hk (sq_nonneg B)]

end TetrominoDeposition.Ages.Diagram
