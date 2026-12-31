/-
Le Chen. Free lists, whole-pair prices and the three failure events. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Scales

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ)
open Variables (Scales)

/-- Finite deterministic endpoints. The list can be empty or have repeats.
In the second case a single offer belongs to the whole pair. -/
inductive Layout (m : ℕ)
  | free (site : Fin m → ℤ)
  | pairs (ends : Fin m → ℤ × ℤ)

variable {m : ℕ}

def Layout.price (l : Layout m) (r : Fin m → ℝ) : Price :=
  match l with
  | .free site => Free site r
  | .pairs ends => Pairs ends r

def Layout.fits (l : Layout m) (R U : ℝ) : Prop :=
  match l with
  | .free site => ∀ i, |(site i : ℝ)| ≤ R
  | .pairs ends => ∀ i, |((ends i).1 : ℝ)| ≤ U ∧ |((ends i).2 : ℝ)| ≤ U

/-- Ordinary backward time, with both faces retained. -/
def slab (a T : ℝ) (X : AxisZ) (p : History) : Prop :=
  p.Across X none (before a) (after (a+T))

/-- Only a finite maximum can lie in the closed interval. -/
def Hits (a T b : ℝ) (l : Layout m) (r : (Fin m → ℝ) × ℝ) (X : AxisZ) : Prop :=
  ∃ z : ℝ, Maximum (slab a T X) (l.price r.1) ↑z ∧ z ∈ Icc r.2 (r.2+b)

/-- A deterministic layer is tested before or after its possible launch. -/
def WideAt (a T b w : ℝ) (c : Layer) (l : Layout m) (r : Fin m → ℝ) (X : AxisZ) : Prop :=
  let U := Contender (slab a T X) (l.price r) b
  ∃ p q, U p ∧ U q ∧ p.On none c ∧ q.On none c ∧ w < |(p.site c : ℝ) - q.site c|

/-- One event over every ordinary layer, including random launch times. -/
def Wide (a T b w : ℝ) (l : Layout m) (r : Fin m → ℝ) (X : AxisZ) : Prop :=
  ∃ c, WideAt a T b w c l r X

end TetrominoDeposition.Shells.Diameter
