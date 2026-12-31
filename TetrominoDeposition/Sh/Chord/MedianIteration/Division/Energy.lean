/-
Le Chen. P:sh-chord A4c. Square and product integrals over fresh coordinates. Book, Chapters
14 and 20. Adapted from Cell/StripTruncationEnergy and StripTruncationPair.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.Joint
public import TetrominoDeposition.Cell.StripJensen

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link

open Graphical Cell
open Cell.Chord (ramp_pull StripInvariant stripAverage stripAverage_meas stripAverage_sq pairing
  select_meas takeRows)

namespace Marked

variable {ρ : Measure Film} [IsProbabilityMeasure ρ]

namespace Truncation

variable {κ : Measure Catalogue} [IsProbabilityMeasure κ] {X : Film → Film → Film} {U Z : Film → ℝ}
  {J : Film → Catalogue → ℝ} {B : ℝ} {W L : ℕ}

def fresh (ρ : Measure Film) (X : Film → Film → Film) (F : Film → ℝ) (f : Film) :=
  ∫ g, F (X f g) ∂ρ

lemma disintegrate (hx : MeasurePreserving (uncurry X) (ρ.prod ρ) ρ)
    {F : Film → ℝ} (hf : Integrable F ρ) :
    Integrable (fresh ρ X F) ρ ∧ (∫ f, fresh ρ X F f ∂ρ) = ∫ f, F f ∂ρ := by
  have hi := hx.integrable_comp_of_integrable hf
  exact ⟨hi.integral_prod_left, (integral_prod _ hi).symm.trans
    (ramp_pull hx hf.aemeasurable).integral_eq⟩

omit [IsProbabilityMeasure ρ] [IsProbabilityMeasure κ] in
lemma read_square (ht : MeasurePreserving tape ρ κ)
    {F : Film → ℝ} {A : Catalogue → ℝ} (hm : Measurable A) (f : Film)
    (he : ∀ g, F (X f g) = A (tape g)) :
    fresh ρ X (fun g => F g ^ 2) f = ∫ x, A x ^ 2 ∂κ := by
  simp only [fresh, he]
  exact (ramp_pull ht (hm.pow_const (2:ℕ)).aemeasurable).integral_eq

lemma energy (ht : MeasurePreserving tape ρ κ)
    (hx : MeasurePreserving (uncurry X) (ρ.prod ρ) ρ) (hs : StripInvariant κ W)
    (hu : MemLp U 2 ρ) (hz : MemLp Z 2 ρ)
    (hm : ∀ f, Measurable (J f)) (hb : ∀ᵐ f ∂ρ, ∀ᵐ x ∂κ, |J f x| ≤ 2*B)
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

variable {w G : Film → ℝ}
  {A V : Catalogue → ℝ} {S : Set ℤ}

def term (G w U : Film → ℝ) (f : Film) := G f * (w * U) f

omit [IsProbabilityMeasure ρ] [IsProbabilityMeasure κ] in
lemma read_pair (ht : MeasurePreserving tape ρ κ)
    (hg : Measurable A) (hv : Measurable V) (f : Film)
    (eg : ∀ g, G (X f g) = A (tape g))
    (ew : ∀ᵐ g ∂ρ, w (X f g) = w f)
    (ev : ∀ g, U (X f g) = V (tape g)) :
    fresh ρ X (term G w U) f = w f * pairing κ A V := by
  have he : ∀ᵐ g ∂ρ, term G w U (X f g) = w f * (A (tape g) * V (tape g)) := by
    filter_upwards [ew] with g h
    rw [term, Pi.mul_apply, h, eg, ev, mul_left_comm]
  rw [fresh, integral_congr_ae he, integral_const_mul]
  exact congrArg (w f * ·) (ramp_pull ht (hg.mul hv).aemeasurable).integral_eq

omit [IsProbabilityMeasure κ] in
lemma read_change (ht : MeasurePreserving tape ρ κ) (hg : Measurable A)
    (S : Set ℤ) (f : Film) (eg : ∀ g, G (X f g) = A (tape g)) :
    (∫ p, change X S G (f,p) ^ 2 ∂ρ.prod ρ) =
      ∫ p : Catalogue × Catalogue, (A p.1 - A (takeRows S p.1 p.2)) ^ 2 ∂κ.prod κ := by
  have hm := ((hg.comp measurable_fst).sub (hg.comp (select_meas S))).pow_const (2:ℕ)
  simp only [change, eg, spliceRows_tape]
  exact (ramp_pull (ht.prod ht) hm.aemeasurable).integral_eq

end Truncation

end Marked

end TetrominoDeposition.Sh.Link
