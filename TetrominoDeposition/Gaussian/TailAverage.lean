/-
Le Chen. Average a uniform one-block estimate over an independent tail. Book, Chapter 16. The
comparison follows sections 32 and 38 of the all-sticky draft directed by James Stephens.
-/
module

public import TetrominoDeposition.Gaussian.WalkTail
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Gaussian

open Graphical

/-- In A the offset c is the only retained random parameter. In B it
is independent of the added walk displacement z. The bound holds for
every fixed offset before we average. -/
lemma tail_average {ν : Law} [IsProbabilityMeasure ν] {ρ : Measure ℝ}
    [IsProbabilityMeasure ρ] {z c : Profile ℝ → ℝ} (hz : HasLaw z ρ ν)
    (hc : Measurable c) (hi : IndepFun c z ν) (A : ℝ → ℝ) (B : ℝ × ℝ → ℝ)
    (hm : StronglyMeasurable B) (ha : Integrable (fun Y => A (c Y)) ν)
    (hb : Integrable (fun Y => B (c Y,z Y)) ν) {K : ℝ}
    (he : ∀ u, |A u - ∫ v, B (u,v) ∂ρ| ≤ K) :
    |(∫ Y, A (c Y) ∂ν) - (∫ Y, B (c Y,z Y) ∂ν)| ≤ K := by
  let η := ν.map c
  have hl : HasLaw c η ν := ⟨hc.aemeasurable,rfl⟩
  have : IsProbabilityMeasure η := (Measure.isProbabilityMeasure_map_iff
    hc.aemeasurable).mpr inferInstance
  have hp : HasLaw (fun Y => (c Y,z Y)) (η.prod ρ) ν :=
    (indepFun_iff_hasLaw_prodMk_prod hl hz).mp hi
  have hj : Integrable B (η.prod ρ) := by
    rw [← hp.map_eq, integrable_map_measure hm.aestronglyMeasurable hp.aemeasurable]
    exact hb
  let G (u : ℝ) := ∫ v, B (u,v) ∂ρ
  have hg : Integrable G η := hj.integral_prod_left
  have eq : (∫ Y, B (c Y,z Y) ∂ν) = ∫ Y, G (c Y) ∂ν :=
    (hp.integral_comp hm.aestronglyMeasurable).trans
      ((integral_prod B hj).trans (hl.integral_comp hg.aestronglyMeasurable).symm)
  rw [eq, ← integral_sub (g := fun Y => G (c Y)) ha (hl.integrable_comp hg)]
  have h : ‖∫ Y, A (c Y) - G (c Y) ∂ν‖ ≤ ∫ _ : Profile ℝ, K ∂ν :=
    norm_integral_le_of_norm_le (integrable_const _) (Filter.Eventually.of_forall fun Y => by
      rw [Real.norm_eq_abs]
      exact he (c Y))
  simpa only [Real.norm_eq_abs,integral_const,probReal_univ,one_smul] using h

end TetrominoDeposition.Gaussian
