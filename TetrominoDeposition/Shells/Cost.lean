/-
Le Chen. Rewards, costs and the ordinary passage interface. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Geometry
public import TetrominoDeposition.Cell.PassageTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells

open Graphical (Counts good Time routes)

def History.cost (p : History) (v : ℝ) : ℝ := v * p.duration - p.reward
def History.centered (p : History) (v : ℝ) : ℝ := (p.reward : ℝ) - v * p.duration

/-- A finite attained value or the specified missing value.
There is no numerical fallback for an unbounded family. -/
def Best {α : Type} [Preorder α] (S : Set α) (m : WithBot α) : Prop :=
  (S = ∅ ∧ m = ⊥) ∨ ∃ r : α, IsGreatest S r ∧ m = ↑r

def LeastCost (P : History → Prop) (v : ℝ) (m : WithTop ℝ) : Prop :=
  (¬ (∃ p, P p)) ∧ m = ⊤ ∨
    ∃ p, P p ∧ m = ↑(p.cost v) ∧ ∀ q, P q → p.cost v ≤ q.cost v

def Endpoints (X : Cell.AxisZ) (o : ZeroOption) (a b : Layer)
    (i y : ℤ) (p : History) : Prop :=
  p.Across X o a b ∧ p.start = i ∧ p.finish = y

/-- Supplier obligation. Physical time runs from s to t. The history
starts at output i and ends at input y. The cuts include t and exclude s.
The unused positive half can be arbitrary. -/
def PassageAgreement : Prop :=
  ∀ (n : Counts), good n → ∀ (b : Cell.Bits) (u : Cell.RecordZ) (s t : Time), s ≤ t →
    let X := (u, Cell.storeField (Cell.fieldOf n b))
    let a := before (-(t : ℝ))
    let c := before (-(s : ℝ))
    ∀ i : ℤ,
      {w | ∃ p : History, p.Across X none a c ∧ p.start = i ∧
        w = (p.word, p.finish, p.reward)} = routes n (Cell.marks b) s t i ∧
      ∀ y : ℤ, Best (History.reward '' {p | Endpoints X none a c i y p})
        (Cell.passage n (Cell.marks b) s t y i)

end TetrominoDeposition.Shells
