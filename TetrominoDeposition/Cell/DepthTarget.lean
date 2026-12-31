/-
Le Chen. Forward and backward search on the line. Book, Chapters 4 and 16. The offsets
describe the same launch in both directions.
-/
module

public import TetrominoDeposition.Cell.PassageTarget
public import TetrominoDeposition.Cell.FlatTarget
public import TetrominoDeposition.Graphical.Series

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

/-- Fix the physical output for the incoming score, the input for the outgoing one. -/
inductive EndFixed where
  | output
  | input

def EndFixed.pin : EndFixed → ℤ → ℤ → ℤ
  | .output, _, y => y
  | .input, x, _ => x

/-- Choose a reader offset c and then an output offset j. Times increase
strictly and are allowed to equal the terminal time. Skips are allowed. -/
def ahead (n : Counts) (t : Time) (J C : Finset ℤ) : ℕ → ℤ → Time → Prop
  | 0, _, _ => True
  | k+1, x, s => ∃ u ∈ Ioc s t, ∃ c ∈ C, ring n (x-c) u ∧
      ∃ j ∈ J, ahead n t J C k (x-c+j) u

def seek (side : EndFixed) (n : Counts) (J C : Finset ℤ) (s t : Time) (z : ℤ) (k : ℕ) :=
  match side with
  | .output => series n s J C k z (Ioc s t)
  | .input => ahead n t J C k z s

/-- First failure minus one. The fallback is used only off the full event. -/
def extent (e : ℕ → Prop) : ℕ := by
  classical
  exact if h : ∃ k, ¬e (k+1) then Nat.find h else 0

def DepthLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (e : Ω → ℕ → Prop) (a : ℝ) : Prop :=
  (∀ k, NullMeasurableSet {ω | e ω k} P ∧ P.real {ω | e ω k} ≤ a ^ k / k.factorial) ∧
  let D := fun ω => extent (e ω)
  AEMeasurable D P ∧ Integrable (fun ω => (D ω : ℝ)) P ∧
    (∫ ω, (D ω : ℝ) ∂P) ≤ Real.exp 1 * a ∧
    ∀ θ : ℝ, Integrable (fun ω => Real.exp (θ * D ω)) P ∧
      (∫ ω, Real.exp (θ * D ω) ∂P) ≤ Real.exp (Real.exp θ * a)

def outputs := Finset.Icc (0 : ℤ) 3
def inputs := Finset.Icc (-1 : ℤ) 4

/-- Every actual route is included in both searches. For the one-cell
catalogue, the sharper search has only three possible offset pairs. -/
def RouteBounds : Prop :=
  ∀ n b s t y cs x q, Route n b s y (Ioc s t) cs x q →
    |x-y| ≤ 4 * (cs.length : ℤ) ∧ |q| ≤ 4 * (cs.length : ℤ) ∧
    ∀ side : EndFixed, seek side n outputs inputs s t (side.pin x y) cs.length ∧
      (∀ B : Bits, b = marks B →
        seek side n {0} {-1,0,1} s t (side.pin x y) cs.length ∧
        |x-y| ≤ (cs.length : ℤ) ∧ 0 ≤ q ∧ q ≤ (cs.length : ℤ))

/-- One common event for all finite windows, marks and fixed endpoints. -/
def TwoSearches.{u} : Prop :=
  RouteBounds ∧
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N →
    (∀ side J C s t, s ≤ t → ∀ z,
      DepthLaw P (fun ω => seek side (N ω) J C s t z)
        (J.card * C.card * ((t : ℝ) - s))) ∧
    ∀ᵐ ω ∂P, good (N ω) ∧
      (∀ side J C s t, s ≤ t → ∀ z k,
        let e := seek side (N ω) J C s t z
        e k ↔ k ≤ extent e) ∧
      ∀ s t, s ≤ t → ∀ b : Marks, ∀ z : ℤ,
        let I := {x | passage (N ω) b s t x z ≠ ⊥}
        let O := {y | passage (N ω) b s t z y ≠ ⊥}
        I.Finite ∧ I.Nonempty ∧ O.Finite ∧ O.Nonempty

end TetrominoDeposition.Cell
