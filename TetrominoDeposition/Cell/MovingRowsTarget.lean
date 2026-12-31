/-
Le Chen. Independent moving strips for one interval of marked clocks. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.ClipTranslationsTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

/-- The list acts from left to right. Its entries are start, duration,
and signed displacement in sites. -/
def windSlides : List (Time × Time × ℤ) → (Counts × Marks) → Counts × Marks
  | [], x => x
  | (t,s,k)::v, x => windSlides v (slideRecord t s k x)

def undoSlides (v : List (Time × Time × ℤ)) :=
  v.reverse.map (fun p => (p.1,p.2.1,-p.2.2))

def moveRows (k : ℤ) (x : Counts × Marks) :=
  (shift (-k) x.1,shiftMarks (-k) x.2)

/-- Read all the rows of strip i, including the marks. -/
def stripRows (W : ℕ) (i : ℤ) (x : Counts × Marks) (j : Fin W) :=
  let a := i*(W:ℤ)+(j.val:ℤ)
  (x.1 a,fun k => x.2 (a,k))

/-- Keep rows in S from x and take the others from y. -/
def takeRows (S : Set ℤ) (x y : Counts × Marks) : Counts × Marks := by
  classical
  exact (fun i => if i ∈ S then x.1 i else y.1 i,
    fun p => if p.1 ∈ S then x.2 p else y.2 p)

def rowSwap (S : Set ℤ) (p : (Counts × Marks) × (Counts × Marks)) :=
  (takeRows S p.1 p.2,takeRows S p.2 p.1)

end Chord

open Chord

/-- Put the clock in coordinates x+c+νt up to l, using the same
deterministic operation for every clock law. -/
def MovingRows.{v} : Prop :=
  ∀ (l : Time) (c ν : ℝ),
    ∃ plan : List (Time × Time × ℤ),
    let F := windSlides plan
    let G := windSlides (undoSlides plan)
    Measurable F ∧ Measurable G ∧
    (∀ W : ℕ, 0 < W → ∀ (i x : ℤ) (t : Time),
      (x:ℝ)+c+ν*t ∈ Ico ((i:ℝ)*W) (((i:ℝ)+1)*W) ↔
        x+⌊c+ν*t⌋ ∈ Ico (i*(W:ℤ)) ((i+1)*(W:ℤ))) ∧
    ∀ (α : unitInterval) (Ω : Type v) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → Counts) (M : Ω → Bits),
      MarkedClocks α P N M →
      let D := fun ω => (N ω,marks (M ω))
      let μ := P.map D
      MeasurePreserving F μ μ ∧ MeasurePreserving G μ μ ∧
      (∀ᵐ ω ∂P,
        let r := D ω
        G (F r) = r ∧ F (G r) = r ∧ resumeAt l (F r) = resumeAt l r ∧
        (∀ k : ℤ, F (moveRows k r) = moveRows k (F r) ∧
          G (moveRows k r) = moveRows k (G r)) ∧
        ∀ t ∈ Ioc 0 l, ∀ (x : ℤ) (g : Mark),
          fires (F r).1 (F r).2 (x+⌊c+ν*t⌋) t g ↔ fires r.1 r.2 x t g) ∧
      (∀ W : ℕ, 0 < W → iIndepFun (fun i ω => stripRows W i (F (D ω))) P) ∧
      ∀ S : Set ℤ, MeasurePreserving (rowSwap S) (μ.prod μ) (μ.prod μ)

end TetrominoDeposition.Cell
