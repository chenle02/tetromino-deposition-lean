/-
Le Chen. S6 insertion. Increasing observables on a finite ordered space. Book, Chapter 16.
-/
module

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Order.UpperLower.Basic

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Shells.Insertion

variable {X : Type} [Preorder X] [MeasurableSpace X] [Fintype X]
  [MeasurableSingletonClass X] {μ ν : Measure X} [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure μ] in
private lemma cube_nonneg (h : ∀ A : Set X, IsUpperSet A → μ A ≤ ν A)
    (g : X → ℝ) (hg : Monotone g) (hn : ∀ x, 0 ≤ g x) :
    (∫ x, g x ∂μ) ≤ ∫ x, g x ∂ν := by
  have hm := measurable_of_countable g
  have hμ : 0 ≤ᵐ[μ] g := Eventually.of_forall hn
  have hν : 0 ≤ᵐ[ν] g := Eventually.of_forall hn
  have hi : Integrable g ν := .of_finite
  rw [integral_eq_lintegral_of_nonneg_ae hμ hm.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hν hm.aestronglyMeasurable]
  apply ENNReal.toReal_mono hi.lintegral_lt_top.ne
  rw [lintegral_eq_lintegral_meas_lt μ hμ hm.aemeasurable,
    lintegral_eq_lintegral_meas_lt ν hν hm.aemeasurable]
  apply lintegral_mono
  intro t
  apply h
  intro x y hxy hx
  exact lt_of_lt_of_le hx (hg hxy)

lemma cube_integral [OrderBot X] (h : ∀ A : Set X, IsUpperSet A → μ A ≤ ν A)
    (g : X → ℝ) (hg : Monotone g) :
    (∫ x, g x ∂μ) ≤ ∫ x, g x ∂ν := by
  have hu : Integrable g μ := .of_finite
  have hv : Integrable g ν := .of_finite
  have hh := cube_nonneg h (fun x => g x - g ⊥)
    (fun _ _ he => sub_le_sub (hg he) le_rfl) (fun x => sub_nonneg.mpr (hg bot_le))
  rw [integral_sub hu (integrable_const _),integral_sub hv (integrable_const _),
    integral_const,integral_const,probReal_univ,probReal_univ,one_smul,sub_le_sub_iff_right] at hh
  exact hh

end TetrominoDeposition.Shells.Insertion
