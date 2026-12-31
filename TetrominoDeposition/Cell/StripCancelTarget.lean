/-
Le Chen. Exterior cancellation and the cost of one strip visit. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.AvoidPick
public import TetrominoDeposition.Cell.StripMedianReader

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Chord

/-- At fixed exterior of the child, R reads the full physical record
from the moving rows. Replacing strip i must leave all marked launches
outside its space-time region unchanged almost surely. The weight w
can be the parent indicator at this exterior. -/
def StripCancel.{v} : Prop :=
  ∀ (α : unitInterval) (Ω : Type v) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → Counts) (M : Ω → Bits),
    MarkedClocks α P N M →
    let μ := P.map fun ω => (N ω,marks (M ω))
    ∀ (T a b : Time) (ν u : ℝ) (W : ℕ) (i : ℤ) (B : ℝ),
      0 < W → 0 ≤ B →
      let S := (inStrip W i)ᶜ
      let F := stripTimes T a b ν W i
      ∀ R : Catalogue → Counts × Bits, Measurable R →
        (∀ᵐ x ∂μ, good (R x).1 ∧ exactDepth (R x).1) →
        (∀ᵐ p ∂μ.prod μ, sameExterior T F (R p.1) (R (takeRows S p.1 p.2))) →
        ∀ (side : Bool) (c z q : ℝ) (G V : Catalogue → ℝ),
          Measurable G → MemLp G 2 μ →
          (∀ᵐ x ∂μ, G x = rampTail side c z q (recordScore T u ((R x).1,marks (R x).2))) →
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
