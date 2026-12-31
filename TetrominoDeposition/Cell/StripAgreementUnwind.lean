/-
Le Chen. Exterior agreement for a refreshed child in moving coordinates. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripAgreementTarget
public import TetrominoDeposition.Cell.NullCrossings

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Graphical

open Chord

namespace StripAgreement

/-- All local times, including the possible floor crossings. -/
def aligned (l : Time) (v : SlideList) (c ν : ℝ) (g : Film) : Prop :=
  ∀ r ∈ Ioc 0 l, ∀ (z : ℤ) (e : Mark),
    fired (windFilm (undoSlides v) g) z r e ↔ fired g (z+⌊c+ν*r⌋) r e

lemma aligned_ae {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]
    (hc : MarkedClocks α ρ frames flags) {l : Time} {v : SlideList}
    {K : Finset Time} {c ν : ℝ}
    (hk : ∀ r ∈ Ioc 0 l, r ∉ K → kickAt v r = ⌊c+ν*r⌋) :
    ∀ᵐ g ∂ρ, aligned l v c ν g := by
  have hw := wind_outside hc (d := fun r => ⌊c+ν*r⌋) hk
  filter_upwards [(winds_mp hc (undoSlides v)).quasiMeasurePreserving.ae hw] with g hg
  intro r hr z e
  have h := hg r hr z e
  rw [wind_undo] at h
  exact h.symm

end StripAgreement

end TetrominoDeposition.Cell
