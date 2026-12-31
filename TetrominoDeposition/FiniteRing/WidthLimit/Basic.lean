/- Le Chen. T:width-limit. The two power averages and their common centers. Book, Chapter 6. -/
module

public import TetrominoDeposition.FiniteRing.WidthLimitTarget
public import TetrominoDeposition.LineVariance.CenteredCouplingTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter MeasureTheory ProbabilityTheory Function Set
open scoped Topology

namespace TetrominoDeposition.FiniteRing.Limit

open Graphical LineVariance TetrominoDeposition.Ring

def avg {L : ℕ} [NeZero L] (q : ℕ) (h : Surface L) : ℝ :=
  mean (fun x => h x ^ q)

def mse {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) (c : ℝ) : ℝ :=
  ∫ ω, (X ω - c)^2 ∂P

def site (q : ℕ) (t : Time) (x : ℤ) (n : Counts) (b : Marks) : ℝ :=
  (lineHeight n b t x : ℝ)^q

def spot (K i : ℕ) : ℤ := (i : ℤ) * (2 * (K : ℤ) + 1)

def board (L : ℕ) [NeZero L] (n : Counts) (b : Marks) (s : Time) : Surface L :=
  height (centeredStream L n b) (total (centeredClocks L n) s)

variable {Ω : Type*} [MeasurableSpace Ω]

def moment (P : Measure Ω) (N : Ω → Counts) (B : Ω → Marks) (t : Time) (q : ℕ) : ℝ :=
  ∫ ω, site q t 0 (N ω) (B ω) ∂P

end TetrominoDeposition.FiniteRing.Limit
