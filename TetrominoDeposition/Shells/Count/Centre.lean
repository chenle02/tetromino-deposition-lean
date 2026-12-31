/-
Le Chen. Fixed centres, their boxes and exterior observations. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Common.Target
public import TetrominoDeposition.Shells.Free.Target

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ Tag)

abbrev Centre := ℝ × ℝ

def InBox (r W : ℝ) (z : Centre) (t : ℝ) (i : ℤ) : Prop :=
  t ∈ Icc z.1 (z.1+r) ∧ i ∈ siteWindow z.2 (4*W)

variable {I : Type} {Y : Type*}

/-- Multiplicities in the finite deterministic family count toward packing. -/
def Packed [Fintype I] (N r W : ℝ) (D : ℕ) (z : I → Centre) : Prop :=
  (∀ i, 0 ≤ (z i).1-8*r ∧ (z i).1+8*r ≤ N) ∧
  ∀ a b : ℝ, (Finset.univ.filter fun i =>
    (z i).1 ∈ Icc a (a+r) ∧ (z i).2 ∈ Icc b (b+W)).card ≤ D

/-- Agreement off the union, with the same independent data. -/
def Outside (r W : ℝ) (z : I → Centre) (X X' : AxisZ) : Prop :=
  ∀ t (m : Tag), (∀ i, ¬ InBox r W (z i) t m.1) → (Launch X t m ↔ Launch X' t m)

def Exterior {β : Type*} (r W : ℝ) (z : I → Centre) (g : AxisZ × Y → β) : Prop :=
  ∀ X X', RegularAxis X → RegularAxis X' → Outside r W z X X' →
    ∀ y : Y, g (X,y) = g (X',y)

/-- One local event at each centre, chosen independently of the family. -/
def Tests (μ : Measure AxisZ) (r W ξ : ℝ) (G : Centre → Set AxisZ) : Prop :=
  ∀ z, MeasurableSet (G z) ∧
    (Common.box z.1 z.2 r W).Local (fun X => X ∈ G z) ∧ 1-ξ ≤ μ.real (G z)

end TetrominoDeposition.Shells.Count
