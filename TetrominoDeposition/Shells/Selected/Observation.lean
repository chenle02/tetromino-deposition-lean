/-
Le Chen. Observed trajectory, exterior and marked selection. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.Lists

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Variables (Scales)
open Diameter (slab)

variable {m : ℕ}

/-- One winner is extreme at all the ordinary layers. -/
def Chosen (T : ℝ) (site : Fin m → ℤ) (r : Fin m → ℝ)
    (right : Bool) (X : AxisZ) :=
  Extreme (slab 0 T X) right (fun i s => ∃ k, site k = i ∧ r k = s)
    (fun _ => ↑(0:ℝ))

/-- The restriction records the initial site in the interval and
every step, including the tag and time of an occupied stay. Before
and after each move are distinguished. -/
def SameData (a t : ℝ) (X Y : AxisZ) (p q : History) : Prop :=
  p.restrict (before a) (after (a+t)) = q.restrict (before a) (after (a+t)) ∧
  ∀ u ∉ Icc a (a+t), ∀ z, Launch X u z ↔ Launch Y u z

/-- An observed event on the record is determined by these data.
The selection condition is imposed only for regular records on
which an extreme winner exists. -/
def Observed (T a t : ℝ) (site : Fin m → ℤ) (r : Fin m → ℝ) (right : Bool)
    (A : Set AxisZ) : Prop :=
  MeasurableSet A ∧
  ∀ X Y, RegularAxis X → RegularAxis Y →
  ∀ p q, Chosen T site r right X p → Chosen T site r right Y q →
    SameData a t X Y p q → (X ∈ A ↔ Y ∈ A)

/-- A finite list of site intervals at prescribed layers and one
upper bound on the cost over the whole observed interval. -/
structure Test where
  k : ℕ
  cut : Fin k → Layer
  allowed : Fin k → Set ℤ
  cap : ℝ

def Test.fits (a t : ℝ) (L : Test) : Prop :=
  ∀ j, IsLayer none (L.cut j) ∧ L.cut j ∈ Icc (before a) (after (a+t)) ∧
    OrdConnected (L.allowed j)

def Test.passes (v a t : ℝ) (L : Test) (X : AxisZ) (p : History) : Prop :=
  slab a t X p ∧ p.cost v ≤ L.cap ∧ ∀ j, p.site (L.cut j) ∈ L.allowed j

end TetrominoDeposition.Shells.Selected
