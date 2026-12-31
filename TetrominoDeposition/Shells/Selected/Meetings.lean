/-
Le Chen. Every long subinterval contains a meeting with each extreme. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.Observation

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Variables (Scales)
open Diameter (slab)

variable {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}

/-- Existence at each deterministic duration and list, for either
extreme. Nonemptiness of the list does not require distinct sites. -/
def Selection (P : Measure Ω) (f : Ω → AxisZ) : Prop :=
  ∀ T : ℝ, 0 < T → ∀ m : ℕ, 0 < m → ∀ (site : Fin m → ℤ) (r : Fin m → ℝ),
    ∀ᵐ ω ∂P, ∀ right, ∃ p, Chosen T site r right (f ω) p

def MeetsOften (T h b : ℝ) (site : Fin m → ℤ) (r : Fin m → ℝ) (X : AxisZ) : Prop :=
  ∀ p, Contender (slab 0 T X) (Free site r) b p →
    ∀ right q, Chosen T site r right X q →
    ∀ x y : ℝ, 0 ≤ x → y ≤ T → h ≤ y-x →
      ∃ c, time c ∈ Ioo x y ∧ p.MeetsAt q none c

/-- Simultaneous in all contenders, time intervals and extremes
for any one deterministic list. -/
def Frequent (P : Measure Ω) (f : Ω → AxisZ) (S : Scales) : Prop :=
  ∀ p κ : ℝ, 1 ≤ p → κ ∈ Ioo (0:ℝ) (1/2) →
    ∃ θ c C : ℝ, 0 < θ ∧ 0 < c ∧ 0 < C ∧ ∀ᶠ T : ℝ in atTop,
    ∀ m : ℕ, 0 < m → ∀ site : Fin m → ℤ, (∀ i, |(site i : ℝ)| ≤ T^p) →
    ∀ r : Fin m → ℝ,
      P.real {ω | ¬ MeetsOften T (T^(1-θ)) (S.B (T^(1-κ))) site r (f ω)} ≤ C*T^(-c)

end TetrominoDeposition.Shells.Selected
