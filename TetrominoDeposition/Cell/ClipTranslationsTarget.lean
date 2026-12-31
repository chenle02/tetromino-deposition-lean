/-
Le Chen. Clipping, averaging translated children and testing the parent. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.ChildCountTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {Ω : Type*} [MeasurableSpace Ω]

def intervalReadMean (P : Measure Ω) (D : Ω → Counts × Marks)
    (G : Counts × Marks → ℝ) (t s : Time) (x : Counts × Marks) :=
  ∫ ω, G (renewPiece t s x (D ω)) ∂P

def retained (P : Measure Ω) (D : Ω → Counts × Marks)
    (G : Counts × Marks → ℝ) (t s h l : Time) (x : Counts × Marks) :=
  (∫ ω, G (renewPiece t s x (renewPiece h l (D ω) (resumeAt (t+h) x))) ∂P) -
    intervalReadMean P D G t s x

def clippedChild (P : Measure Ω) (D : Ω → Counts × Marks)
    (G : Counts × Marks → ℝ) (t s h l : Time) (B : ℝ) (x : Counts × Marks) :=
  let V := fun y => min B (max (-B) (retained P D G t s h l y))
  V x - intervalReadMean P D V t s x

def shifts (L : ℕ) := Finset.Icc (-(L:ℤ)) (L:ℤ)

/-- Use the inverse translation in the child alone. -/
def averageSlide (Z : Counts × Marks → ℝ) (t l : Time) (W L : ℕ) (x : Counts × Marks) :=
  (∑ k ∈ shifts L, Z (slideRecord t l (-(k*(W:ℤ))) x)) / ((shifts L).card:ℝ)

def parentTest (P : Measure Ω) (D : Ω → Counts × Marks)
    (F : Counts × Marks → ℝ) (b : Bool) (m z q : ℝ) (t s : Time) (x : Counts × Marks) :=
  let H := fun y => if (1-2/q)*z < fromMedian b m (F y) then (1:ℝ) else 0
  if 1/2 ≤ intervalReadMean P D H t s x then (1:ℝ) else 0

def replacementDiff (D : Ω → Counts × Marks)
    (F : Counts × Marks → ℝ) (t s : Time) (p : Ω × Ω) :=
  F (D p.1)-F (renewPiece t s (D p.1) (D p.2))

def pairing (P : Measure Ω) (F G : Ω → ℝ) := ∫ ω, F ω * G ω ∂P

def across (j n : ℕ) (f : ℕ → ℕ → ℝ) :=
  ∑ i ∈ Finset.range j, ∑ k ∈ Finset.range n, f i k

end Chord

open Chord

/-- Conditional on the median ramp, independent changes, scale comparisons
and translation estimate of a single division. -/
def ClipTranslations.{v} : Prop :=
  ∀ D₀ : ℝ, 1 ≤ D₀ → ∃ C : ℝ, 1 ≤ C ∧
    ∀ (α : unitInterval) (Ω : Type v) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → Counts) (M : Ω → Bits),
      MarkedClocks α P N M →
      ∀ (T s l : Time) (j n : ℕ), 0 < T → 0 < j → 0 < n →
        (j:Time)*s = T → (n:Time)*l = s →
        ∀ (b : Bool) (w m z q A R π S B H : ℝ) (W L : ℕ),
          0 < z → 8 ≤ q → 1 ≤ A → (j:ℝ)*n ≤ R → 0 < π → 0 < S →
          0 < B → B ≤ 2*S → (j:ℝ)*n*B^2 ≤ 4*A^4*S^2 → H < z/q →
          let D := fun ω => (N ω,marks (M ω))
          let F := recordScore T w
          let G := rampTail b m z q ∘ F
          let X := G ∘ D
          let Q := P.prod P
          let t := fun i : ℕ => (i:Time)*s
          let h := fun k : ℕ => (k:Time)*l
          let Y := fun i : ℕ => fun a : ℤ => G ∘ slideRecord (t i) s (a*(W:ℤ)) ∘ D
          rampMoment P X z q π D₀ S →
          sideMass P (F ∘ D) b m ((1-2/q)*z) ≤ D₀*π →
          (∀ i < j, Q.real {p | H < |replacementDiff D F (t i) s p|} ≤ R^(-(10000:ℝ))*π) →
          (∀ i < j, ∀ k < n,
            excessMoments Q (replacementDiff D G (t i+h k) l) B R π D₀ S ∧
            freshEnergy P D G (t i+h k) l ≤ D₀*π*B^2) →
          (∀ a ∈ shifts L, (∑ i ∈ Finset.range j, ∫ ω, (X ω-Y i a ω)^2 ∂P) ≤
            D₀*A^(-(590:ℝ))*S^2*π) →
          let U := fun i k => childEffect P D G (t i) s (h k) l
          let Z := fun i k => clippedChild P D G (t i) s (h k) l B
          let V := fun i k => averageSlide (Z i k) (t i+h k) l W L ∘ D
          let I := fun i => parentTest P D F b m z q (t i) s ∘ D
          (∀ i < j, ∀ k < n,
            let Z' := Z i k ∘ D
            MemLp Z' 2 P ∧ MemLp (V i k) 2 P ∧
            (∀ᵐ ω ∂P, |Z' ω| ≤ 2*B ∧ |V i k ω| ≤ 2*B) ∧
            (∫ ω, (U i k ω-Z' ω)^2 ∂P) ≤ C*R^(-(8000:ℝ))*S^2*π ∧
            (∫ ω, Z' ω^2 ∂P) ≤ (∫ ω, U i k ω^2 ∂P) ∧
            (∫ ω, U i k ω^2 ∂P) ≤ C*π*B^2) ∧
          across j n (fun i k => |pairing P X (U i k)-pairing P X (Z i k ∘ D)|) ≤
            C*R^(-(3999:ℝ))*S^2*π ∧
          (∀ a ∈ shifts L,
            across j n (fun i k => |pairing P (X-Y i a) (Z i k ∘ D)|) ≤
              C*A^(-(290:ℝ))*S^2*π ∧
            ∀ i < j, ∀ k < n, pairing P (Y i a) (Z i k ∘ D) =
              pairing P X (Z i k ∘ slideRecord (t i+h k) l (-(a*(W:ℤ))) ∘ D)) ∧
          across j n (fun i k => |pairing P X (Z i k ∘ D)-pairing P X (V i k)|) ≤
            C*A^(-(290:ℝ))*S^2*π ∧
          (∀ i < j, (∫ ω, I i ω ∂P) ≤ C*π ∧
            P.real {ω | X ω ≠ 0 ∧ I i ω = 0} +
            P.real {ω | I i ω = 1 ∧ fromMedian b m (F (D ω)) ≤ (1-3/q)*z} ≤
              C*R^(-(10000:ℝ))*π) ∧
          across j n (fun i k => |pairing P X (V i k)-pairing P X (I i * V i k)|) ≤
            C*R^(-(4999:ℝ))*S^2*π

end TetrominoDeposition.Cell
