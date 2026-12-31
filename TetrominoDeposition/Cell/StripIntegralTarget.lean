/-
Le Chen. Integrating a single weighted strip estimate over the exterior. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripSectionTarget
public import TetrominoDeposition.Cell.StripFilmLift

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Cell

open Chord Graphical

/-- D is read on the original film. On inserting a fresh child it must
become the revealed difference of a bounded section. Only sectionwise
existence is required. The last inequality is the input to StripRestrict. -/
def StripIntegral : Prop :=
  ∀ (T a l : Time) (ν : ℝ), a+l ≤ T →
    let c := -ν * ((T : ℝ) - a)
    ∃ (v : SlideList) (K : Finset Time), endsBy v l ∧
      (∀ r ∈ Ioc 0 l, r ∉ K → kickAt v r = ⌊c+ν*r⌋) ∧
      ∀ (α : unitInterval) (ρ : Measure Film) [IsProbabilityMeasure ρ],
        MarkedClocks α ρ frames flags →
        let μ := ρ.map tape
        let X := refreshChild a l v
        let Q := ρ.prod (ρ.prod ρ)
        ∀ (u : ℝ) (side : Bool) (m z q : ℝ) (W : ℕ) (i : ℤ) (B : ℝ),
          0 < W → 0 ≤ B →
          ∀ w D : Film → ℝ, Measurable w → Measurable D →
            (∀ᵐ f ∂ρ, 0 ≤ w f ∧ w f ≤ 1) →
            (∀ᵐ f ∂ρ, ∀ᵐ g ∂ρ, w (X f g) = w f) →
            (∀ᵐ f ∂ρ, ∃ V : Catalogue → ℝ, Measurable V ∧
              (∀ᵐ x ∂μ, |V x| ≤ 2*B) ∧
              ∀ᵐ g ∂ρ, D (X f g) = stripDiff μ W V i (tape g)) →
            let S := (inStrip W i)ᶜ
            let F := stripTimes T a (a+l) ν W i
            let R := fun f => (frames f, flags f)
            let E := {f | avoidPath T u (R f) ∉ avoidFamily T F (R f)}
            let G := rampReader T u side m z q ∘ R
            let Δ := fun p : Film × Film × Film =>
              G (X p.1 p.2.1) - G (X p.1 (spliceRows S p.2))
            MeasurableSet E ∧ Integrable D ρ ∧ (∀ᵐ f ∂ρ, |D f| ≤ 4*B) ∧
            Integrable Δ Q ∧
            |pairing ρ G (w * D)| ≤
              2*B * (∫ f, E.indicator (fun h => w h * |D h|) f ∂ρ) +
              8*B * ∫ p, max (|Δ p| - B) 0 ∂Q

end TetrominoDeposition.Cell
