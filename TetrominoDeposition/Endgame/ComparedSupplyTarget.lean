/-
Le Chen. The comparison of the moments in the doubling argument. Book, Chapter 16 (in the
proof of L:tt-double).
-/
module

public import TetrominoDeposition.Endgame.SampleSupplyTarget
public import TetrominoDeposition.Endgame.FirstSupplyTarget

@[expose] public section
noncomputable section

open MeasureTheory
open scoped NNReal

namespace TetrominoDeposition.Endgame

open Graphical Cell

universe u

/-- T04. A comparison of the stationary law with the walk for offers on the window of
exponent w gives the comparison of the moments through degree three, and of the
covariance, for the normalized triples of the samples of `SampleSupply`. -/
def ComparedSupply : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) → ∀ v B : ℝ → ℝ,
    CommonVelocityOn.{u} α v → PhysicalScaleProps v B → FixedTailBounds.{u} α v B →
    ∀ g, Triple.ReadsPassage (v 0) g →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
    ∀ (σ : Gaussian.Law) [IsProbabilityMeasure σ], StationaryRoughness.{u} α (v 0) σ →
    ∀ (d : ℝ≥0) (ν : Gaussian.Law) [IsProbabilityMeasure ν], 0 < d → Gaussian.Walk ν d →
      let D := lineData v B N M
      ∀ w d₀ ε e : ℝ, 0 < ε → ε < d₀ → d₀ < w → 5 * ε < e →
        Offers.Compare D.B w e (fun _ => σ) ν →
        let r := Doubling.radius D.B ε
        let X := fun n => Triple.middleLaw (D.B n) (r n) (Triple.middleSample g P D ν n)
        let X' := fun n => Triple.freshLaw (D.B n) (r n) (Triple.freshSample g P D ν n)
        (∀ n, IsProbabilityMeasure (X n)) ∧ (∀ n, IsProbabilityMeasure (X' n)) ∧
          Doubling.Compared X X' ε e

end TetrominoDeposition.Endgame
