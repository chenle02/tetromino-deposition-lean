/-
Le Chen. The cost of a single strip at fixed child exterior. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripAgreementTarget
public import TetrominoDeposition.Cell.StripRampTarget

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Cell

open Chord Graphical

/-- For almost every exterior the same plan and reader cover every strip.
The section V is the bounded input to strip revelation. -/
def StripSection : Prop :=
  ∀ (T a l : Time) (ν : ℝ), a+l ≤ T →
    let c := -ν * ((T : ℝ) - a)
    ∃ (v : SlideList) (K : Finset Time), endsBy v l ∧
      (∀ r ∈ Ioc 0 l, r ∉ K → kickAt v r = ⌊c+ν*r⌋) ∧
      ∀ (α : unitInterval) (ρ : Measure Film) [IsProbabilityMeasure ρ],
        MarkedClocks α ρ frames flags →
        let μ := ρ.map tape
        ∀ (u : ℝ) (side : Bool) (m z q : ℝ), ∀ᵐ f ∂ρ,
          let R := readChild a l v f
          let G := rampReader T u side m z q ∘ R
          Measurable G ∧ MemLp G 2 μ ∧
          ∀ (W : ℕ) (i : ℤ) (B : ℝ) (V : Catalogue → ℝ),
            0 < W → 0 ≤ B → Measurable V → (∀ᵐ x ∂μ, |V x| ≤ 2*B) →
            let S := (inStrip W i)ᶜ
            let F := stripTimes T a (a+l) ν W i
            let E := {x | avoidPath T u (R x) ∉ avoidFamily T F (R x)}
            let D := stripDiff μ W V i
            let H := fun p : Catalogue × Catalogue =>
              max (|G p.1 - G (takeRows S p.1 p.2)| - B) 0
            MeasurableSet E ∧ Measurable D ∧ Integrable D μ ∧
            (∀ᵐ x ∂μ, |D x| ≤ 4*B) ∧ Integrable H (μ.prod μ) ∧
            ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
              |w * pairing μ G D| ≤
                2*B*w * (∫ x in E, |D x| ∂μ) + 8*B * ∫ p, H p ∂μ.prod μ

end TetrominoDeposition.Cell
