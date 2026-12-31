/-
Le Chen. S6 insertion. Translated readers for both signed halves. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Insertion.Points

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ Tag)

abbrev Reader := Band → Origin → AxisZ → Code

def store : Cell.Axis → AxisZ := Prod.map Cell.storeField Cell.storeField

def axis (X : AxisZ) : Cell.Axis :=
  (fun z t => (X.1 z t).toNat,fun z t => (X.2 z t).toNat)

/-- Extraction uses ordinary launches, on all regular pairs. The first
component advances in positive backward duration. The recentering clause
relates the same local code to Cell.Axis at the translated origin. -/
def Extraction (read : Reader) : Prop :=
  ∀ b : Band, 0 < b.span →
    Measurable (uncurry (read b)) ∧
    ∀ o X, RegularAxis X →
      Proper b (read b o X) ∧
      (∀ t z, Holds (read b o X) t z ↔
        t ∈ Ioo (0:ℝ) b.span ∧ z.1 ∈ b.sites ∧ Launch X (o.1+t) (o.2+z.1,z.2)) ∧
      store (axis X) = X ∧
      read b o X = read b (0,0) (store (Cell.recenter o.1 o.2 (axis X)))

/-- Count added points in the same convention as Cell.storeField.
Time zero belongs to neither half. -/
def increment (o : Origin) (d : Code) (positive : Bool)
    (z : Tag) (s : Graphical.Time) : ℤ :=
  ((Finset.range d.1).filter fun i =>
    let t := o.1 + (d.2 i).1
    (o.2 + (d.2 i).2.1,(d.2 i).2.2) = z ∧
      if positive then 0 < t ∧ t ≤ (s:ℝ) else 0 < -t ∧ -t ≤ (s:ℝ)).card

variable {I : Type}

/-- Apply a fixed subcollection, on the same stored records. -/
def update (o : I → Origin) (J : Finset I) (X : AxisZ) (d : I → Code) : AxisZ :=
  (fun z s => X.1 z s + ∑ i ∈ J, increment (o i) (d i) true z s,
   fun z s => X.2 z s + ∑ i ∈ J, increment (o i) (d i) false z s)

end TetrominoDeposition.Shells.Insertion
