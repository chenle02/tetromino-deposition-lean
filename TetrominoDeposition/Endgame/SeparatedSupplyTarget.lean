/-
Le Chen. The separated increments and the two ages of the doubling argument. Book, Chapter 16
(in the proof of L:tt-double).
-/
module

public import TetrominoDeposition.Endgame.SampleSupplyTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Endgame

open Graphical Cell

universe u

namespace Triple

/-- The observations at radius r with the losses of the four path cuts. -/
def farSample {Ω : Type*} [MeasurableSpace Ω] (g : ℕ → Counts × Marks → Offers.Row)
    (P : Measure Ω) (D : LocalData Ω) (ν : Gaussian.Law) (n r : ℕ) : Measure FarSample :=
  (P.prod ν).map (localFar D (nextRow g D n) n r)

end Triple

/-- T10. On the samples of `SampleSupply`, for every reader of the clocks. One family
of joint laws of the walk and its gain at zero serves the first interval, the fresh
interval and the doubled interval. Its covariance is that of the actual gain at every
age and radius. At the radius of the doubling argument the four path cuts cost less
than every power, and the cut increments have the two independence relations and the
zero mean of E:tt-far. -/
def SeparatedSupply : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) → ∀ v B : ℝ → ℝ,
    CommonVelocityOn.{u} α v → PhysicalScaleProps v B → FixedTailBounds.{u} α v B →
    ∀ g, Triple.ReadsPassage (v 0) g →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
    ∀ (d : ℝ≥0) (ν : Gaussian.Law) [IsProbabilityMeasure ν], Gaussian.Walk ν d →
      let D := lineData v B N M
      let S := Triple.middleSample g P D ν
      let F := Triple.freshSample g P D ν
      let κ := Triple.ageLaw S
      (∀ m, IsProbabilityMeasure (κ m)) ∧ Triple.Ages S F κ ∧
      (∀ m r : ℕ, Triple.ageCov κ m r =
        covariance (D.gain m 0) (fun w => (w.2 r - w.2 (-(r : ℤ))) ^ 2) (P.prod ν)) ∧
      ∀ ε : ℝ, 0 < ε →
        let r := Doubling.radius D.B ε
        let Λ := fun n => Triple.farSample g P D ν n (r n)
        (∀ n, AEMeasurable (Triple.localFar D (Triple.nextRow g D n) n (r n)) (P.prod ν)) ∧
          Triple.Cuts r S Λ ∧ Triple.Separated Λ

end TetrominoDeposition.Endgame
