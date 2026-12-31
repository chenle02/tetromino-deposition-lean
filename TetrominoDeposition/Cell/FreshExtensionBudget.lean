/-
Le Chen. The gain comparison on a fresh extension. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.FreshExtensionYoung

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace FreshExtension

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {C R θ S m A : ℝ}

def budget (C R θ : ℝ) := (∑' i, weight i)*(R^2*C^4/θ^3)

lemma allowance (hθ : 0 < θ) (hs : 0 < S) (R : ℝ) (F : ℤ → Ω × Ω → ℝ)
    (hi : ∀ i, Integrable (F i) (P.prod P))
    (hf : ∀ i, Integrable (fun p => (F i p-m)^4) (P.prod P))
    (hb : ∀ i, (∫ p, (F i p-m)^4 ∂P.prod P) ≤ (C*A⁻¹*S)^4) :
    ∃ V : Ω → ℝ, Integrable V P ∧
      (∫ f, V f ∂P) ≤ budget C R θ * (A⁻¹)^4*S ∧
      ∀ᵐ f ∂P, 0 ≤ V f ∧ ∀ i : ℤ, ∀ M : ℝ, 0 ≤ M →
        1+|(i:ℝ)| ≤ R*(1+M) →
          (∫ y, F i (f,y) ∂P) ≤ m + θ*S*(1+M) + V f := by
  let G := fun i p => fee R θ S i * (F i p-m)^4
  have hg : ∀ i, Integrable (G i) (P.prod P) := fun i => (hf i).const_mul _
  have hp : ∀ i p, 0 ≤ G i p :=
    fun i p => mul_nonneg (fee_nonneg hθ hs R i) (by positivity)
  let L := fun i f => ∫ y, G i (f,y) ∂P
  have hl : ∀ i, Integrable (L i) P := fun i => (hg i).integral_prod_left
  have hn : ∀ i f, 0 ≤ L i f := fun i f => integral_nonneg (fun _ => hp i _)
  have hc : ∀ i, (∫ f, L i f ∂P) ≤ weight i * ((R^2*C^4/θ^3)*(A⁻¹)^4*S) := by
    intro i
    unfold L
    rw [← integral_prod _ (hg i),← fee_budget hθ hs]
    unfold G
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hb i) (fee_nonneg hθ hs R i)
  obtain ⟨V,hv,hm,hu⟩ := sum_bound L (by positivity) hl hn hc
  refine ⟨V,hv,hm.trans_eq (by unfold budget; ring),?_⟩
  filter_upwards [hu,ae_all_iff.mpr (fun i => (hi i).prod_right_ae),
    ae_all_iff.mpr (fun i => (hg i).prod_right_ae)] with f h h₁ h₂
  refine ⟨h.1,fun i M hM he => ?_⟩
  have hr := integral_mono (h₁ i) ((integrable_const (m+θ*S*(1+M))).add (h₂ i))
    (fun y => charge hθ hs hM he (F i (f,y)) m)
  rw [integral_add' (integrable_const _) (h₂ i),integral_const,probReal_univ,one_smul] at hr
  exact hr.trans (add_le_add_right (h.2 i) _)

end FreshExtension

end TetrominoDeposition.Cell
