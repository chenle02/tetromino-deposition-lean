/-
Le Chen. Integrability of offered and smoothed maxima. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Gaussian.Smooth
public import Mathlib.MeasureTheory.Order.Lattice

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Gaussian

open Graphical

variable {I : Finset ℤ} {τ : ℝ} {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
lemma sup_integrable (hI : I.Nonempty) {z : ℤ → Ω → ℝ}
    (hz : ∀ i ∈ I, Integrable (z i) P) :
    Integrable (fun ω => I.sup' hI fun i => z i ω) P := by
  have h : Integrable (I.sup' hI z) P :=
    Finset.sup'_induction hI z (p := fun g => Integrable g P) (fun _ hf _ hg => hf.sup hg) hz
  exact h.congr (Eventually.of_forall fun _ => Finset.sup'_apply _ _ _)

lemma offered_integrable {μ : Law} [IsProbabilityMeasure μ] (hI : I.Nonempty)
    (f : ℤ → ℝ) (h : ∀ i : ℤ, Integrable (fun X : Profile ℝ => X i) μ) :
    Integrable (offered I hI f) μ :=
  sup_integrable hI (z := fun i (X : Profile ℝ) => X i + f i)
    fun i _ => (h i).add (integrable_const _)

lemma smooth_meas (I : Finset ℤ) (τ : ℝ) {z : ℤ → Ω → ℝ}
    (hm : ∀ i ∈ I, Measurable (z i)) :
    Measurable (fun ω => smooth I τ (fun i => z i ω)) :=
  measurable_const.mul (Finset.measurable_fun_sum I
    (f := fun i ω => Real.exp (z i ω / τ)) fun i hi => ((hm i hi).div_const τ).exp).log

lemma smooth_integrable (hI : I.Nonempty) (hτ : 0 < τ) {z : ℤ → Ω → ℝ}
    (hm : ∀ i ∈ I, Measurable (z i)) (hz : ∀ i ∈ I, Integrable (z i) P) :
    Integrable (fun ω => smooth I τ (fun i => z i ω)) P := by
  have hs := sup_integrable hI hz
  refine (hs.abs.add (integrable_const (τ * Real.log I.card))).mono'
    (smooth_meas I τ hm).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  obtain ⟨h₁,h₂⟩ := smooth_bounds hI hτ (fun i => z i ω)
  have h₀ := mul_nonneg hτ.le (Real.log_nonneg (show 1 ≤ (I.card:ℝ) by
    exact_mod_cast Finset.card_pos.mpr hI))
  rw [Real.norm_eq_abs]
  simp only [Pi.add_apply]
  exact abs_le.mpr ⟨by linarith only [h₀,h₁,neg_le_abs (I.sup' hI fun i => z i ω)],
    h₂.trans (add_le_add_left (le_abs_self _) _)⟩

end TetrominoDeposition.Gaussian
