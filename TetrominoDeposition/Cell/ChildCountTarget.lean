/-
Le Chen. Variance contributions under subdivision of a time interval. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.MedianRampsTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

/-- Replace (t,t+s] in x by the initial piece of y. -/
def renewPiece (t s : Time) (x y : Counts × Marks) :=
  prependRecord t x (prependRecord s y (resumeAt (t+s) x))

variable {Ω : Type*} [MeasurableSpace Ω]

def pieceMean (P : Measure Ω) (D : Ω → Counts × Marks)
    (G : Counts × Marks → ℝ) (t s : Time) (ω : Ω) :=
  ∫ ω', G (renewPiece t s (D ω) (D ω')) ∂P

/-- Average the rest of the parent while retaining the child at offset h. -/
def childEffect (P : Measure Ω) (D : Ω → Counts × Marks)
    (G : Counts × Marks → ℝ) (t s h l : Time) (ω : Ω) :=
  (∫ ω', G (renewPiece t s (D ω)
    (renewPiece h l (D ω') (resumeAt (t+h) (D ω)))) ∂P) -
  pieceMean P D G t s ω

def pieceEnergy (P : Measure Ω) (D : Ω → Counts × Marks)
    (G : Counts × Marks → ℝ) (s : Time) (j : ℕ) :=
  ∑ i ∈ Finset.range j, ∫ ω, (G (D ω)-pieceMean P D G ((i:Time)*s) s ω)^2 ∂P

def childEnergy (P : Measure Ω) (D : Ω → Counts × Marks)
    (G : Counts × Marks → ℝ) (s l : Time) (j n : ℕ) :=
  ∑ i ∈ Finset.range j, ∑ k ∈ Finset.range n,
    ∫ ω, (childEffect P D G ((i:Time)*s) s ((k:Time)*l) l ω)^2 ∂P

def freshEnergy (P : Measure Ω) (D : Ω → Counts × Marks)
    (G : Counts × Marks → ℝ) (t s : Time) :=
  ∫ p : Ω × Ω, (G (D p.1)-G (renewPiece t s (D p.1) (D p.2)))^2 ∂P.prod P

end Chord

open Chord

/-- Conditional on square integrability. The last estimate uses the
independent replacement bound and the upper scale ratio. -/
def ChildCount.{v} : Prop :=
  ∀ α : unitInterval, ∀ (Ω : Type v) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → Counts) (M : Ω → Bits),
    MarkedClocks α P N M →
    ∀ T : Time, 0 < T → ∀ (w : ℝ) (Φ : ℝ → ℝ), Measurable Φ →
      let D := fun ω => (N ω,marks (M ω))
      let G := Φ ∘ recordScore T w
      MemLp (G ∘ D) 2 P →
      ∀ (s : Time) (j : ℕ), 0 < j → (j:Time)*s = T →
        let R := pieceEnergy P D G
        variance (G ∘ D) P ≤ R s j ∧
        2*R s j = (∑ i ∈ Finset.range j, freshEnergy P D G ((i:Time)*s) s) ∧
        (∀ (l : Time) (n : ℕ), 0 < n → (n:Time)*l = s →
          2*R s j ≤ R l (j*n)+childEnergy P D G s l j n ∧
          ∀ i < j, ∀ k < n,
            let U := childEffect P D G ((i:Time)*s) s ((k:Time)*l) l
            MemLp U 2 P ∧ (∫ ω, U ω^2 ∂P) = (∫ ω, G (D ω)*U ω ∂P)) ∧
        ∀ C π A Y S : ℝ, 0 ≤ C → 0 ≤ π → 0 ≤ Y →
          Y ≤ 2*Real.sqrt ((s:ℝ)/T)*S →
          (∀ i < j, freshEnergy P D G ((i:Time)*s) s ≤ C*π*(A^2*Y)^2) →
          R s j ≤ (j:ℝ)*C*π*(A^2*Y)^2 ∧
            (j:ℝ)*C*π*(A^2*Y)^2 ≤ 4*C*A^4*π*S^2

end TetrominoDeposition.Cell
