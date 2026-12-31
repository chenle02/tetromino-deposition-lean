/-
Le Chen. T:sh-order, I13e–g. Change and success at one fixed origin. Book, Chapter 20.
Adapts Sh.AnchorCrossingsTarget Strip.kernel.
-/
module

public import TetrominoDeposition.Sh.UprightCrossingsTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped Classical NNReal ENNReal

namespace TetrominoDeposition.Sh.Upright.Crossing

open Shells
open Cell (AxisZ Tag)
open Shells.Variables (Scales)
open Shells.Diameter (Region)
open Shells.Lines (Clock Datum Adds Agree Change Coupled Allowed)

namespace Strip

variable (q : Strip)

/-- A fixed-origin version with arbitrary seed. The eventual translated
draw is extracted from this change applied at the origin. -/
def basic (μ : Measure AxisZ) (δ e H η σ C : ℝ) : Prop :=
  ∃ (V : Type) (_ : MeasurableSpace V) (ν : Measure V) (_ : IsProbabilityMeasure ν)
    (U : Clock → V → Points) (f : Clock → V → Clock),
    Change q.core U f ∧ (∀ X x u, u ∈ U X x → u.2.2 = true) ∧
    ∀ (ι : Type) [Fintype ι], Fintype.card ι ≤ 4 →
    ∀ (Θ : Measure (ι → Clock)) [IsProbabilityMeasure Θ], Coupled Θ μ q.core →
      (∀ᵐ w ∂Θ.prod ν, ∀ i, Adds (U (w.1 i) w.2) (w.1 i) (f (w.1 i) w.2)) ∧
      (Θ.prod ν).map (fun w i => f (w.1 i) w.2) ≤ ENNReal.ofReal C • Θ ∧
      ∃ G : Set (ι → Clock), MeasurableSet G ∧ 1-η ≤ Θ.real G ∧
        (∀ X Y, (∀ i, Agree (Region.mk q.a (q.a+q.d*q.r) univ) (X i).1 (Y i).1) →
          (X ∈ G ↔ Y ∈ G)) ∧
        (∀ X ∈ G, ∀ i j, Agree q.core (X i).1 (X j).1) ∧
        ∀ k : ℕ, k = 1 ∨ k = 2 →
          ∃ A : Set ((ι → Clock) × (Fin k → Datum) × V), MeasurableSet A ∧
            (∀ w ∈ A, ∀ i, let X := w.1 i
              let Y := f X w.2.2
              Adds (U X w.2.2) X Y ∧ q.succeeds w.2.1 e σ H (U X w.2.2) Y.1) ∧
            ∀ X ∈ G, ∀ l : Fin k → Datum, Allowed q.D δ q.d l →
              1/C ≤ ν.real {x | (X,l,x) ∈ A}

end Strip

end TetrominoDeposition.Sh.Upright.Crossing
