/-
Le Chen. Sticky units on the existing marked one-cell line. Book, Chapters 13 and 14.
-/
module

public import TetrominoDeposition.Cell.BondsTarget
public import TetrominoDeposition.Graphical.Reader

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ages

open Graphical

open Cell

/-- One positive fraction on the existing marked line. The same sample is
used for every slope and every subinterval. -/
structure Diagram (Ω : Type*) [MeasurableSpace Ω] where
  α : unitInterval
  pos : 0 < (α : ℝ)
  law : Measure Ω
  prob : IsProbabilityMeasure law
  N : Ω → Counts
  B : Ω → Bits
  clocks : MarkedClocks α law N B

attribute [instance] Diagram.prob

namespace Diagram

variable {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω)

def d : ℝ := Real.sqrt X.α
def drift : ℝ := X.d * ((1 - (X.α : ℝ)) / (X.α : ℝ))
def physical (s : ℝ) : Time := (s / (X.α : ℝ)).toNNReal

/-- The sticky interval (a,a+p] in physical time. Used for a,p ≥ 0. -/
def slab (a p : ℝ) : Window := moveWindow (X.physical a) (initialWindow (X.physical p))

def speed (u : ℝ) : ℝ :=
  velocity X.law X.N (marks ∘ X.B) (u / X.d) / X.d - X.drift

def physicalGap (u : ℝ) : ℝ :=
  let v := velocity X.law X.N (marks ∘ X.B)
  v u - v 0

/-- The affine term is already subtracted in the incoming score. -/
def score (a p u : ℝ) (y : ℤ) (ω : Ω) : ℝ :=
  X.d * lineScore (X.N ω) (marks (X.B ω)) y (X.slab a p) .output (u / X.d) -
    X.drift * p

def gradient (a p u : ℝ) (y : ℤ) (ω : Ω) : ℝ :=
  X.d * bond (scores (X.N ω) (marks (X.B ω))) (X.slab a p) (u / X.d) y

/-- A real score at a reachable pair only. Missing starts have no witness.
The two endpoints are sites, not displacements. -/
def HasScore (a p u : ℝ) (x y : ℤ) (ω : Ω) (q : ℝ) : Prop :=
  let w := X.slab a p
  ∃ k : ℤ, passage (X.N ω) (marks (X.B ω)) w.val.1 w.val.2 x y = ↑k ∧
    q = X.d * k - X.drift * p + u * ((x : ℝ) - y)

/-- Evolve a profile on fresh clocks, subtracting the mean S reward.
The result is not pinned again. -/
def evolve (t : ℝ) (P : Profile ℝ) (ω : Ω) (y : ℤ) : ℝ :=
  X.d * flow realStep (X.N ω) (marks (X.B ω)) 0 (fun i => P i / X.d)
    (X.physical t) y - X.drift * t

def mean (p u : ℝ) : ℝ := ∫ ω, X.score 0 p u 0 ω ∂X.law

def fluct (p u : ℝ) : ℝ := ∫ ω, |X.score 0 p u 0 ω - X.mean p u| ∂X.law

def ageDistance (u t T : ℝ) : ℝ :=
  ∫ ω, |X.gradient 0 t u 0 ω - X.gradient (t-T) T u 0 ω| ∂X.law

end Diagram

end TetrominoDeposition.Ages
