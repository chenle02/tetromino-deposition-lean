/-
Le Chen. Concatenation and the lower speed estimate on the integer line. Book, Chapter 4.
-/module

public import TetrominoDeposition.Cell.Prepend
public import Mathlib.Probability.Moments.MGFAnalytic

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → ℝ} {m : ℕ} {F : Ω → Gains m} {a θ : ℝ}

lemma lower_slope (hi : ∀ θ : ℝ, Integrable (fun ω => Real.exp (θ * Z ω)) P)
    (h : a < ∫ ω, Z ω ∂P) :
    ∃ θ : ℝ, θ < 0 ∧ cgf Z P θ < θ*a := by
  have e : integrableExpSet Z P = univ := eq_univ_of_forall hi
  have h₀ : (0 : ℝ) ∈ interior (integrableExpSet Z P) := by simp [e]
  have hd := (analyticAt_cgf h₀).differentiableAt.hasDerivAt
  rw [deriv_cgf_zero h₀,probReal_univ,div_one] at hd
  have ht := hd.tendsto_slope_zero.mono_left (nhdsLT_le_nhdsNE _)
  have hn : ∀ᶠ θ : ℝ in 𝓝[<] 0, θ < 0 := self_mem_nhdsWithin
  obtain ⟨θ,hθ,he⟩ := (hn.and (ht.eventually (lt_mem_nhds h))).exists
  change a < θ⁻¹ • (cgf Z P (0+θ) - cgf Z P 0) at he
  rw [zero_add,cgf_zero,sub_zero,smul_eq_mul,← div_eq_inv_mul] at he
  exact ⟨θ,hθ,by rw [mul_comm]; exact (lt_div_iff_of_neg hθ).mp he⟩

end TetrominoDeposition.Cell
