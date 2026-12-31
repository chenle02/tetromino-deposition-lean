/-
Le Chen. Energy under refreshing and averaging translations. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripTruncationCauchy
public import TetrominoDeposition.Cell.StripClipSlide
public import TetrominoDeposition.Cell.StripJensen

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripTruncation

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {μ : Measure Catalogue}
  [IsProbabilityMeasure μ] {X : Film → Film → Film} {U Z : Film → ℝ}
  {V J : Film → Catalogue → ℝ} {B : ℝ} {W L : ℕ}

def fresh (ρ : Measure Film) (X : Film → Film → Film) (F : Film → ℝ) (f : Film) :=
  ∫ g, F (X f g) ∂ρ

lemma disintegrate (hx : MeasurePreserving (uncurry X) (ρ.prod ρ) ρ)
    {F : Film → ℝ} (hf : Integrable F ρ) :
    Integrable (fresh ρ X F) ρ ∧ (∫ f, fresh ρ X F f ∂ρ) = ∫ f, F f ∂ρ := by
  have hi := hx.integrable_comp_of_integrable hf
  exact ⟨hi.integral_prod_left, (integral_prod _ hi).symm.trans
    (ramp_pull hx hf.aemeasurable).integral_eq⟩

omit [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ] in
lemma read_square (ht : MeasurePreserving tape ρ μ)
    {F : Film → ℝ} {A : Catalogue → ℝ} (hm : Measurable A) (f : Film)
    (he : ∀ g, F (X f g) = A (tape g)) :
    fresh ρ X (fun g => F g ^ 2) f = ∫ x, A x ^ 2 ∂μ := by
  simp only [fresh, he]
  exact (ramp_pull ht (hm.pow_const (2:ℕ)).aemeasurable).integral_eq

lemma energy (ht : MeasurePreserving tape ρ μ)
    (hx : MeasurePreserving (uncurry X) (ρ.prod ρ) ρ) (hs : StripInvariant μ W)
    (hu : MemLp U 2 ρ) (hz : MemLp Z 2 ρ)
    (hm : ∀ f, Measurable (J f)) (hb : ∀ᵐ f ∂ρ, ∀ᵐ x ∂μ, |J f x| ≤ 2*B)
    (he : ∀ f g, Z (X f g) = J f (tape g))
    (ha : ∀ f g, U (X f g) = stripAverage W L (J f) (tape g)) :
    (∫ f, U f ^ 2 ∂ρ) ≤ ∫ f, Z f ^ 2 ∂ρ := by
  obtain ⟨hi,ei⟩ := disintegrate hx hu.integrable_sq
  obtain ⟨hj,ej⟩ := disintegrate hx hz.integrable_sq
  rw [← ei, ← ej]
  refine integral_mono_ae hi hj ?_
  filter_upwards [hb] with f hf
  rw [read_square ht (stripAverage_meas W L (hm f)) f (ha f),
      read_square ht (hm f) f (he f)]
  exact stripAverage_sq hs L (hm f) hf

end StripTruncation

end TetrominoDeposition.Cell
