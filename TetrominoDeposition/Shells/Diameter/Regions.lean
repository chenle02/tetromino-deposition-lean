/-
Le Chen. Fresh restrictions and association with the exterior fixed. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.Lists

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ)
open Variables (Scales)

/-- A deterministic rectangle uses both marks. An unbounded set of sites
is allowed for a time slab. -/
structure Region where
  lo : ℝ
  hi : ℝ
  sites : Set ℤ

def Region.apart (D E : Region) : Prop :=
  D.hi ≤ E.lo ∨ E.hi ≤ D.lo ∨ Disjoint D.sites E.sites

def Region.Local {R : Type} (D : Region) (g : AxisZ → R) : Prop :=
  ∀ X Y, RegularAxis X → RegularAxis Y →
    (∀ t ∈ Icc D.lo D.hi, ∀ z : Cell.Tag, z.1 ∈ D.sites →
      (Launch X t z ↔ Launch Y t z)) → g X = g Y

/-- One insertion away from all other launch times. The exterior is
unchanged. No monotonicity in its clocks is required. -/
def Region.Increasing (D : Region) (E : Set AxisZ) : Prop :=
  ∀ X Y, RegularAxis X → RegularAxis Y →
    ∀ t ∈ Ioo D.lo D.hi, ∀ z : Cell.Tag, z.1 ∈ D.sites →
      (∀ u, ¬ Launch X t u) →
      (∀ s u, Launch Y s u ↔ Launch X s u ∨ (s = t ∧ u = z)) →
      X ∈ E → Y ∈ E

/-- Line inputs on ordinary clocks. At deterministic shared time faces
there are almost surely no launches. In the second clause, apply association
with the exterior fixed. The first event uses only the fresh clocks. -/
structure ClockLaw (μ : Measure AxisZ) : Prop where
  separate : ∀ (ι : Type) [Fintype ι] (D : ι → Region), (∀ i, (D i).lo < (D i).hi) →
    (∀ i j, i ≠ j → (D i).apart (D j)) →
    ∀ g : ι → AxisZ → ℝ, (∀ i, Measurable (g i)) →
      (∀ i, (D i).Local (g i)) → iIndepFun g μ
  association : ∀ D : Region, D.lo < D.hi → D.sites.Finite →
    ∀ E F : Set AxisZ, MeasurableSet E → MeasurableSet F →
      D.Local (fun X => X ∈ E) → D.Increasing E → D.Increasing F →
      μ.real E * μ.real F ≤ μ.real (E ∩ F)

end TetrominoDeposition.Shells.Diameter
