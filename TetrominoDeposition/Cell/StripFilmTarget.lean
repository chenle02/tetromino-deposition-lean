/-
Le Chen. Exterior cancellation tested on physical clock paths. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripCancelTarget
public import TetrominoDeposition.Cell.ClockFilm

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Cell

open Chord Graphical

/-- Paths are tested on Film and row integrals are taken on Catalogue.
The first conclusion gives the physical row replacement with its law. -/
def StripFilm : Prop :=
  ∀ (α : unitInterval) (ρ : Measure Film) [IsProbabilityMeasure ρ],
    MarkedClocks α ρ frames flags →
    let μ := ρ.map tape
    (∀ S : Set ℤ, ∃ take : Film × Film → Film,
      MeasurePreserving take (ρ.prod ρ) ρ ∧
      ∀ p, tape (take p) = takeRows S (tape p.1) (tape p.2)) ∧
    ∀ (T a b : Time) (ν u : ℝ) (W : ℕ) (i : ℤ) (B : ℝ),
      0 < W → 0 ≤ B →
      let S := (inStrip W i)ᶜ
      let F := stripTimes T a b ν W i
      ∀ R : Catalogue → Counts × Bits, Measurable R →
        (∀ᵐ f ∂ρ, good (R (tape f)).1 ∧ exactDepth (R (tape f)).1) →
        (∀ᵐ p ∂ρ.prod ρ,
          sameExterior T F (R (tape p.1)) (R (takeRows S (tape p.1) (tape p.2)))) →
        ∀ (side : Bool) (c z q : ℝ) (G V : Catalogue → ℝ),
          Measurable G → MemLp G 2 μ →
          (∀ᵐ f ∂ρ, G (tape f) = rampTail side c z q
            (recordScore T u ((R (tape f)).1,marks (R (tape f)).2))) →
          Measurable V → (∀ᵐ x ∂μ, |V x| ≤ 2*B) →
          let m := rowLower μ S G
          let J := fun x => avoidRamp u side c z q (m x - B) (avoidBest T u F (R x))
          let K := rowMean μ S J
          let D := stripDiff μ W V i
          let E := {x | avoidPath T u (R x) ∉ avoidFamily T F (R x)}
          let L := fun x => max (|G x - m x| - B) 0
          let H := fun p : Catalogue × Catalogue =>
            max (|G p.1 - G (takeRows S p.1 p.2)| - B) 0
          MeasurableSet E ∧ Measurable J ∧ Integrable J μ ∧
          Measurable K ∧ seesRows S K ∧ K =ᵐ[μ] J ∧
          pairing μ J D = 0 ∧ pairing μ G D = pairing μ (G-J) D ∧
          (∀ᵐ x ∂μ, (0 < G x - J x → x ∈ E) ∧
            max (G x - J x - 2*B) 0 ≤ L x ∧ max (J x - G x) 0 ≤ L x) ∧
          ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
            |w * pairing μ G D| ≤
              2*B*w * (∫ x in E, |D x| ∂μ) + 8*B * ∫ p, H p ∂μ.prod μ

end TetrominoDeposition.Cell
