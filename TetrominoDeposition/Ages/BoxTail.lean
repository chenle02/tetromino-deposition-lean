/-
Le Chen. A common upper tail in units of one restart cost. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GridTest

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}

variable (X)

def boxEvent (e u l ξ B z r : ℝ) (F : Finset ℤ) : Set Ω :=
  {ω | ∃ p ∈ Icc 0 r, ∃ y ∈ F, ∃ x q, X.HasScore (e-p) p u x y ω q ∧
    z*B < q - p*X.speed u + l/2 * |(x:ℝ) - y - ξ*p|}

def BoxTail (u r l ξ B : ℝ) : Prop :=
  ∀ e s : ℝ, s ∈ Icc 0 r → s ≤ e → ∀ z : ℝ,
    ∀ F : Finset ℤ, (∀ i ∈ F, ∀ j ∈ F, (i:ℝ) - j ≤ B/l) →
      X.law.real (X.boxEvent e u l ξ B z s F) ≤ Real.exp 6 * Real.exp (-z)

def lowAt (e u B : ℝ) (y : ℤ) (p : ℝ) : Set Ω :=
  {ω | X.score (e-p) p u y ω - p*X.speed u < -B}

def LowBound (u r B : ℝ) : Prop :=
  ∀ e s : ℝ, s ∈ Icc 0 r → s ≤ e → ∀ G : Finset ℝ, (∀ p ∈ G, p ∈ Icc 0 s) →
    ∀ y : ℤ, X.law.real (⋃ p : G, X.lowAt e u B y p) ≤ 1/4

end Diagram

end TetrominoDeposition.Ages
