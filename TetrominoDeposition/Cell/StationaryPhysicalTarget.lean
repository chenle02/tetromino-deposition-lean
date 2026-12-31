/- Le Chen. The stationary profile in physical units, from one sticky diagram. Book, Chapter 15
(P:fixed-stationary) and Chapter 16. Supplies the clauses of `StationaryRoughness`
(Cell/TwoProfilesTarget.lean) other than the two roughness estimates, and `hstat`. -/
module

public import TetrominoDeposition.Cell.TwoProfilesTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Cell

open Graphical Endgame Shells.Variables

universe u

/-- The law of the pinned stationary profile in physical units: the
sticky-unit limit law divided by `d = √α`. -/
def physicalLaw {Ω : Type*} [MeasurableSpace Ω] (X : Ages.Diagram Ω)
    (ν : Measure (Profile ℝ)) : Measure (Profile ℝ) :=
  ν.map (fun Y i => Y i / X.d)

/-- The physical mean speed at slope zero on the diagram's clocks. -/
def physicalSpeed {Ω : Type*} [MeasurableSpace Ω] (X : Ages.Diagram Ω) : ℝ :=
  velocity X.law X.N (marks ∘ X.B) 0

/-- Invariance and mean current on one clock space, at every physical time,
with the clocks as the first factor (the order of `StationaryRoughness`). -/
def PhysicalEvolution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (N : Ω → Counts) (M : Ω → Bits) (v₀ : ℝ) (σ : Measure (Profile ℝ)) : Prop :=
  ∀ t : Time,
    HasLaw (fun p : Ω × Profile ℝ =>
      Ages.repin (fun i => height (N p.1) (M p.1) t i p.2)) σ (P.prod σ) ∧
    ∀ i : ℤ, Integrable (fun p : Ω × Profile ℝ =>
        height (N p.1) (M p.1) t i p.2 - p.2 i) (P.prod σ) ∧
      (∫ p, (height (N p.1) (M p.1) t i p.2 - p.2 i) ∂P.prod σ) = (t:ℝ) * v₀

/-- S1–S3, S5–S6 of `StationaryRoughness` on the diagram's own clocks:
pinning, shift, coordinate mean, then the repinned height law and the gain
at every physical time `t`, which is sticky time `α t`. -/
def StationaryPhysical {Ω : Type*} [MeasurableSpace Ω] (X : Ages.Diagram Ω)
    (ν : Measure (Profile ℝ)) : Prop :=
  let σ := physicalLaw X ν
  IsProbabilityMeasure σ ∧ (∀ᵐ Y ∂σ, Y 0 = 0) ∧
  (∀ i : ℤ, HasLaw (fun Y => Ages.repin (shift i Y)) σ σ) ∧
  (∀ i : ℤ, Integrable (fun Y => Y i) σ ∧ (∫ Y, Y i ∂σ) = 0) ∧
  PhysicalEvolution X.law X.N X.B (physicalSpeed X) σ

/-- First step. -/
def StationaryPhysicalSupply : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (X : Ages.Diagram Ω) (ν : Measure (Profile ℝ)),
    X.FlatLimit ν → X.Invariant ν → StationaryPhysical X ν

/-- Second step, if needed: the same σ and the same speed on every marked
clock space at the same α, by law transfer. -/
def StationaryPhysicalTransfer : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (X : Ages.Diagram Ω) (ν : Measure (Profile ℝ)),
    X.FlatLimit ν → X.Invariant ν →
    ∀ (Ω' : Type u) [MeasurableSpace Ω'] (P : Measure Ω') [IsProbabilityMeasure P]
      (N : Ω' → Counts) (M : Ω' → Bits), MarkedClocks X.α P N M →
      PhysicalEvolution P N M (physicalSpeed X) (physicalLaw X ν)

end TetrominoDeposition.Cell
