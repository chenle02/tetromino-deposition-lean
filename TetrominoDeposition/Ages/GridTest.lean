/-
Le Chen. Two-slope crossings and guarded excess on a finite grid. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.FirstHigh
public import TetrominoDeposition.Ages.GridGuard
public import TetrominoDeposition.Ages.GridTail
public import TetrominoDeposition.Ages.ShiftBox

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}

variable (X)

def crossAt (e u l ξ B : ℝ) (F : Finset ℤ) (p : ℝ) : Set Ω :=
  X.highAt e (u+l) (X.speed u+l*ξ) (5*B) F p ∪
  X.highAt e (u-l) (X.speed u-l*ξ) (5*B) F p

def guarded (e u l ξ B : ℝ) (G : Finset ℝ) (y : ℤ) (ω : Ω) : Prop :=
  X.Guard e (u+l) (X.speed u+l*ξ) B G y ω ∧
  X.Guard e (u-l) (X.speed u-l*ξ) B G y ω

def safeExcess (e u l ξ B z : ℝ) (G : Finset ℝ) (F : Finset ℤ) : Set Ω :=
  {ω | ∃ p ∈ G, ∃ y ∈ F, X.guarded e u l ξ B G y ω ∧
    ∃ x q, X.HasScore (e-p) p u x y ω q ∧
      z*B < q - p*X.speed u + l/2 * |(x:ℝ) - y - ξ*p|}

def GridBound (u r l ξ B ε : ℝ) : Prop :=
  ∀ e : ℝ, ∀ G : Finset ℝ, (∀ p ∈ G, p ∈ Icc 0 e) → (∀ p ∈ G, p ≤ r) →
    ∀ F : Finset ℤ, (∀ i ∈ F, ∀ j ∈ F, (i:ℝ) - j ≤ B/l) →
      X.law.real (⋃ p : G, X.crossAt e u l ξ B F p) ≤ ε

end Diagram

end TetrominoDeposition.Ages
