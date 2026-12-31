/-
Le Chen. The middle and fresh samples of the doubling argument. Book, Chapter 16 (in the proof
of L:tt-double).
-/
module

public import TetrominoDeposition.Endgame.LocalSupplyTarget
public import TetrominoDeposition.Endgame.TripleReaderTarget
public import TetrominoDeposition.Endgame.TripleEndpointsTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Endgame

open Graphical Cell

universe u

namespace Triple

variable {Ω : Type*} [MeasurableSpace Ω] (g : ℕ → Counts × Marks → Offers.Row)
  (P : Measure Ω) (D : LocalData Ω) (ν : Gaussian.Law) (n : ℕ)

/-- The row of the clocks in (0,n]. -/
def firstRow : Ω → Offers.Row := g n ∘ fun ω => (D.N ω, Cell.marks (D.A ω))

/-- The row of the clocks in (n,2n]. -/
def nextRow : Ω → Offers.Row :=
  g n ∘ Cell.resumeAt n ∘ fun ω => (D.N ω, Cell.marks (D.A ω))

/-- The walk, its gains at age n and the gain at age 2n, with the second row. -/
def middleSample : Measure MiddleSample := (P.prod ν).map (localMiddle D (nextRow g D n) n)

/-- A fresh walk with one interval of duration n. -/
def freshSample : Measure FreshSample := (P.prod ν).map (localFresh D (firstRow g D n) n)

end Triple

/-- T09. One reader of the clocks serves all spaces. For every Gaussian walk and
every integer age the two samples are measurable, the second row has the law of the
first and is independent of the pinned output, and almost every row has a start within every
radius. At the radius of the doubling argument the gains, the endpoints and the two losses have the
moments used by `TripleAssembly`, and the losses decay faster than every power. -/
def SampleSupply : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) → ∀ v B : ℝ → ℝ,
    CommonVelocityOn.{u} α v → PhysicalScaleProps v B → FixedTailBounds.{u} α v B →
    (∃ g, Triple.ReadsPassage (v 0) g) ∧ ∀ g, Triple.ReadsPassage (v 0) g →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
    ∀ (d : ℝ≥0) (ν : Gaussian.Law) [IsProbabilityMeasure ν], Gaussian.Walk ν d →
      let D := lineData v B N M
      let ρ := fun n : ℕ => P.map (Triple.firstRow g D n)
      let out := fun n : ℕ => (P.prod ν).map (Triple.pinnedHeight D n)
      let S := Triple.middleSample g P D ν
      let F := Triple.freshSample g P D ν
      (∀ n : ℕ,
        HasLaw (Triple.firstRow g D n) (ρ n) P ∧ HasLaw (Triple.nextRow g D n) (ρ n) P ∧
        AEMeasurable (Triple.pinnedHeight D n) (P.prod ν) ∧
        AEMeasurable (Triple.localMiddle D (Triple.nextRow g D n) n) (P.prod ν) ∧
        AEMeasurable (Triple.localFresh D (Triple.firstRow g D n) n) (P.prod ν) ∧
        Triple.Split (S n) (F n) (ρ n) (out n) ν ∧
        ∀ r : ℕ, ∀ᵐ a ∂ρ n, (Offers.sites r a).Nonempty) ∧
      ∀ ε : ℝ, 0 < ε →
        let r := Doubling.radius D.B ε
        let ω := fun n => (S n).map (Triple.readMiddle (r n))
        let ω' := fun n => (F n).map (Triple.readFresh (r n))
        Triple.Gains ω ω' D.B ∧ Triple.Endpoints ω ω' r ∧
          Triple.RapidLosses ω ω' ∧ Triple.Losses ω ω'

end TetrominoDeposition.Endgame
