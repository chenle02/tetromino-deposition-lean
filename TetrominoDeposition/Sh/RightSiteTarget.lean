/-
Le Chen. T:sh-order, B1. One right site at a square anchor cut. Book, Chapter 20
(P:sh-cuts). Statement only.
-/
module

public import TetrominoDeposition.Sh.VacancyLawsTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh

open Graphical Anchor Exchange

universe u

namespace Cuts

/-- Singleton at j with its own deterministic offer before pricing. -/
def single (j : ℤ) (r : ℝ) : Sources :=
  ⟨1, by decide, fun _ => j, fun _ => r⟩

/-- The left class in the ordered-list interface with singleton offer zero. -/
def ofOffers (l : Ordered.Offers) : Sources :=
  ⟨l.size, l.nonempty, l.site, l.offer⟩

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : Ω → Counts)
  (T : Time) (A : Sources) (j : ℤ) (r : ℝ)

/-- Integrate the expected price weight over backward age and site. -/
def x : ℝ := Vacancy.mass P N T A (single j r) Vacancy.X

/-- The corresponding mass for the two separate single insertions. -/
def y : ℝ := Vacancy.mass P N T A (single j r) Vacancy.Y

/-- B1 at one ordered pair of classes. The same r occurs at j and j+1. -/
def RightLaw : Prop :=
  let D := fun k ω => Vacancy.delta (N ω) T A (single k r)
  let E := {ω | Vacancy.meets (N ω) T A (single j r)}
  MemLp (D j) 2 P ∧ MemLp (D (j + 1)) 2 P ∧
  Integrable (fun p => Vacancy.X (N p.2) T A (single j r) p.1) ((cuts 1 T).prod P) ∧
  Integrable (fun p => Vacancy.Y (N p.2) T A (single j r) p.1) ((cuts 1 T).prod P) ∧
  0 ≤ x P N T A j r ∧
  2 * x P N T A j r = (∫ ω, D (j + 1) ω ^ 2 ∂P) - ∫ ω, D j ω ^ 2 ∂P ∧
  NullMeasurableSet E P ∧ y P N T A j r = P.real E

end Cuts

/-- **P:sh-cuts (B1).** The constant in the sum is uniform over all
positive durations, nonempty lists, list sizes and real offers. -/
def AnchorRightSite : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ T : Time, 0 < T → ∀ (A : Sources) (r : ℝ),
        (∀ j : ℤ, (∀ i, A.site i < j) → Cuts.RightLaw P N T A j r) ∧
        ∀ d : ℕ, 1 ≤ d → (∀ i, A.site i ∈ Icc (-(d : ℤ)) 0) →
          (∑ j ∈ Finset.Ico 1 d, Cuts.x P N T A j r) ≤ C * d

end TetrominoDeposition.Sh
