/-
Le Chen. The unrestricted covariances of the doubling argument. Book, Chapter 16 (in the proof
of L:tt-double).
-/
module

public import TetrominoDeposition.Endgame.SeparatedSupplyTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Endgame

open Graphical Cell

universe u

/-- The covariance of the gain at zero at age m with the squared increment of the
input between -r and r. -/
def Triple.gainCov {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (D : LocalData Ω)
    (ν : Gaussian.Law) (m r : ℕ) : ℝ :=
  covariance (D.gain m 0) (fun w => (w.2 r - w.2 (-(r : ℤ))) ^ 2) (P.prod ν)

/-- T05. On the samples of `SampleSupply`, with one radius at both ages, the
covariances of the normalized restricted triples give the unrestricted ones up to
errors smaller than every power. The fresh covariance is that of the actual gain at
age n. The middle one is the difference of those at ages 2n and n, up to such errors. -/
def RestrictedSupply : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) → ∀ v B : ℝ → ℝ,
    CommonVelocityOn.{u} α v → PhysicalScaleProps v B → FixedTailBounds.{u} α v B →
    ∀ g, Triple.ReadsPassage (v 0) g →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
    ∀ (d : ℝ≥0) (ν : Gaussian.Law) [IsProbabilityMeasure ν], Gaussian.Walk ν d →
      let D := lineData v B N M
      let S := Triple.middleSample g P D ν
      let F := Triple.freshSample g P D ν
      let K := Triple.gainCov P D ν
      ∀ ε : ℝ, 0 < ε →
        let r := Doubling.radius D.B ε
        let U := fun n => Triple.middleCov (r n) (S n)
        let V := fun n => Triple.freshCov (r n) (F n)
        Doubling.Restriction D.B (fun n => Triple.middleLaw (D.B n) (r n) (S n)) U ∧
          Doubling.Restriction D.B (fun n => Triple.freshLaw (D.B n) (r n) (F n)) V ∧
          Doubling.Fresh K r V ∧ Doubling.Far K r U

end TetrominoDeposition.Endgame
