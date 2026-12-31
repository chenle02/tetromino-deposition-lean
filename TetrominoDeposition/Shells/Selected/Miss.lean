/-
Le Chen. A single missed interval tested at equally spaced cuts. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.Meetings
public import TetrominoDeposition.Shells.Diameter.Data

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Variables (Scales)
open Diameter (slab)

variable {m : ℕ}

def front (a r : ℝ) {n : ℕ} (i : Fin n) : Layer := before (a + (i.val:ℝ)*r)

/-- The site and cost tests look only at the observed interval. -/
def Miss (v T a r : ℝ) (n : ℕ) (w d : ℝ) (site : Fin m → ℤ) (offer : Fin m → ℝ)
    (right : Bool) (X : AxisZ) : Prop :=
  ∃ q p : History, Chosen T site offer right X q ∧ slab a (n*r) X p ∧ p.Apart q none ∧
    p.cost v ≤ d ∧ ∀ i : Fin n, |(p.site (front a r i) : ℝ) - q.site (front a r i)| ≤ w

def MissBound {Ω : Type*} [MeasurableSpace Ω] (D : Diameter.Data Ω) : Prop :=
  ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ᶠ r : ℝ in atTop,
    ∀ n : ℕ, 0 < n → ∀ T a : ℝ, 0 < T → 0 ≤ a → a+n*r ≤ T →
    ∀ m : ℕ, 0 < m → ∀ (site : Fin m → ℤ) (offer : Fin m → ℝ) (right : Bool),
    D.law.real {ω | Miss D.v T a r n (d*D.W r) (c*n*D.B r) site offer right (D.read ω)} ≤
      Real.exp (-c*n)

end TetrominoDeposition.Shells.Selected
