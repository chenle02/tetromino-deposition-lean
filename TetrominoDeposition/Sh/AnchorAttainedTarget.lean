/-
Le Chen. T:sh-order. The clause `AnchorAttained` of E2 in three parts: the laws,
the affine rays and the slope zero, with their assembly. Book, Chapter 20, proof. Statements
only.
-/
module

public import TetrominoDeposition.Sh.AnchorEquilibriumTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory

namespace TetrominoDeposition.Sh

open Graphical Speed

universe u

/-- The function g is the speed of the anchors for all clocks of the universe. -/
def AnchorSpeedIs (g : ℝ → ℝ) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → Counts),
    Clocks P N → anchorSpeed P N = g

/-- **The laws.** At each slope e interior to no affine interval of the speed, one law of pinned
profiles attains e and has gain g(e). The law is chosen before the clocks. -/
def AnchorSlopeLaws : Prop :=
  ∀ g : ℝ → ℝ, AnchorSpeedIs.{u} g → ∀ e : ℝ, NotInteriorAffine g e →
    ∃ ν : Measure (Profile ℝ), AnchorAttains.{u} e ν ∧ AnchorGain.{u} (g e) ν

/-- **The rays.** Every nontrivial affine interval of the speed lies in an affine ray. -/
def AnchorSpeedRays : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → Counts),
    Clocks P N → AffineRays (anchorSpeed P N)

/-- **The slope zero** is interior to no affine interval of the speed. -/
def AnchorSpeedZero : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → Counts),
    Clocks P N → NotInteriorAffine (anchorSpeed P N) 0

/-- **The assembly.** With the speed clause of E1, by which one function is the speed for all
clocks, the three parts give the clause of E2. -/
def AnchorAttainedAssembly : Prop :=
  AnchorSpeedShape.{u} → AnchorSlopeLaws.{u} → AnchorSpeedRays.{u} → AnchorSpeedZero.{u} →
    AnchorAttained.{u}

end TetrominoDeposition.Sh
