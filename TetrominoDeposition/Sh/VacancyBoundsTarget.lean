/-
Le Chen. T:sh-order, X3. Bounds and ordinary paths at a vacancy. Book, Chapter 20.
Statement only.
-/
module

public import TetrominoDeposition.Sh.VacancyLawsTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
open Set

namespace TetrominoDeposition.Sh

open Graphical Shells Anchor Exchange

namespace Vacancy

/-- K uses the reached sites of either list at this cut. -/
def radius (D : Rows) : ℤ :=
  sSup ((fun i : ℤ => |i|) '' (live D.A ∪ live D.B))

def height (D : Rows) (i : ℤ) : ℝ := (D.H i).unbotD 0

/-- P compares to the centre, R compares successive sites. -/
def localVariation (D : Rows) (z : ℤ) : ℝ :=
  2 + sSup {v | ∃ i : ℤ, |i - z| ≤ 2 ∧ v = |height D i - height D z|}

def reachVariation (D : Rows) : ℝ :=
  2 + sSup {v | ∃ i : ℤ, |i| ≤ radius D + 3 ∧ v = |height D (i+1) - height D i|}

/-- Attainment records the ranges used in the three suprema. -/
def Ranges (D : Rows) (z : ℤ) : Prop :=
  IsGreatest ((fun i : ℤ => |i|) '' (live D.A ∪ live D.B)) (radius D) ∧
  (∀ i, D.H i = ↑(height D i)) ∧
  IsGreatest {v | ∃ i : ℤ, |i - z| ≤ 2 ∧ v = |height D i - height D z|}
    (localVariation D z - 2) ∧
  IsGreatest {v | ∃ i : ℤ, |i| ≤ radius D + 3 ∧ v = |height D (i+1) - height D i|}
    (reachVariation D - 2)

/-- Each deficit uses the unpriced arrival and the ordinary continuation. -/
def Deficits (D : Rows) (z : ℤ) (a d h : ℝ) : Prop :=
  ∃ u w : ℝ, D.A z = ↑u ∧ D.B (z+1) = ↑w ∧
    a - u - height D z ∈ Icc 0 h ∧ d - w - height D (z+1) ∈ Icc 0 h

/-- X4 uses the floor for either departure and the price restriction
whenever a gain is positive. Here a and d are the two class maxima. -/
def PriceBounds (D : Rows) (z : ℤ) (a d : ℝ) : Prop :=
  let P := localVariation D z
  let R := reachVariation D
  (∀ b : ℝ, ∀ j ∈ ({z,z+1} : Set ℤ), max a (d+b) - R ≤ first D b j) ∧
  ∀ b : ℝ, 0 < gain D z b →
    boundary D b z ∧ gain D z b ≤ 1 + 2*P ∧
    |(D.A z).unbotD 0 - ((D.B (z+1)).unbotD 0 + b)| ≤ 1 + 2*P ∧
    Deficits D z a d (1 + 2*P + R) ∧ |b - (a-d)| ≤ 1 + 2*P + R

/-- A full ordinary optimizer through the specified site. Its prefix
attains that arrival including the offer. Its suffix is free at the end. -/
def Through (n : Counts) (T : Time) (A : Sources) (c : Layer) (x : ℤ)
    (h : ℝ) (p : History) : Prop :=
  path n (pre T) (post 0) p ∧ p.site c = x ∧
  ∃ i, p.start = A.site i ∧
    arrival n A (pre T) c x = ↑(A.offer i + pay (p.restrict (pre T) c)) ∧
    continuation n c (post 0) x = ↑(pay (p.restrict c (post 0))) ∧
    maximum n T A - (A.offer i + pay p) ∈ Icc 0 h

/-- A nonempty open price interval, even when a rival is absent,
and two ordinary paths apart on the entire closed prefix. -/
def Witnesses (n : Counts) (T : Time) (A B : Sources) (o : Cut) (h : ℝ) : Prop :=
  let c := face T o.1.toNNReal
  (∃ l r : ℝ, l < r ∧ ∀ b ∈ Ioo l r, boundary (atAge n T A B o.1) b o.2) ∧
  ∃ p q, Through n T A c o.2 h p ∧ Through n T B c (o.2+1) h q ∧
    (p.restrict (pre T) c).Apart (q.restrict (pre T) c) none

end Vacancy

open Vacancy

/-- X3, at every interior cut. The meeting count has its own sharper
deficit bound. All paths here are in the original field. -/
def AnchorVacancyBounds : Prop :=
  ∀ n : Counts, good n → ∀ T : Time, 0 < T → ∀ A B : Sources, Separated A B →
  ∀ o : Cut, o.1 ∈ Ioo 0 (T : ℝ) →
    let D := atAge n T A B o.1
    let z := o.2
    let P := localVariation D z
    let R := reachVariation D
    let a := maximum n T A
    let d := maximum n T B
    Ranges D z ∧ PriceBounds D z a d ∧ X n T A B o ≤ 16 * P^2 ∧
    (0 < Y n T A B o → Deficits D z a d (1 + 2*P)) ∧
    (0 < X n T A B o + Y n T A B o →
      Deficits D z a d (1 + 2*P + R) ∧ Witnesses n T A B o (1 + 2*P + R))

end TetrominoDeposition.Sh
