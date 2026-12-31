/-
Le Chen. Horizon scales and the admissibility test in sticky units. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.StickyClock

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

variable {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω)

def curvature (u h : ℝ) :=
  (X.speed (u+h) + X.speed (u-h))/2 - X.speed u

/-- B(T). The running supremum uses every real age from one to T. -/
def envelope (u θ T : ℝ) : ℝ :=
  sSup ((fun r => (1 + X.fluct r u) * (T/r)^θ) '' Icc 1 T)

def feasible (u cap r D : ℝ) : Set ℝ :=
  {h ∈ Icc 0 cap | r * X.curvature u h ≤ D}

def cutoff (u cap r D : ℝ) : ℝ := sSup (X.feasible u cap r D)

/-- h(T) and w(T) use the original allowance B(T). -/
def slope (u θ cap T : ℝ) := X.cutoff u cap T (X.envelope u θ T)

def width (u θ cap T : ℝ) := X.envelope u θ T / X.slope u θ cap T

/-- D_r, h_r and w_r use the same fixed T and K even when r changes. -/
def budget (u θ T K r : ℝ) := K * X.envelope u θ T * (r/T)^θ

def localSlope (u θ cap T K r : ℝ) := X.cutoff u cap r (X.budget u θ T K r)

def localWidth (u θ cap T K r : ℝ) :=
  X.budget u θ T K r / X.localSlope u θ cap T K r

def rise (u r b : ℝ) (ω : Ω) : ℝ :=
  sSup ((fun y => max (X.score 0 r u y ω - r * X.speed u) 0) ''
    {y : ℤ | |(y : ℝ)| ≤ b})

def shortfall (u r : ℝ) (ω : Ω) := max (r * X.speed u - X.score 0 r u 0 ω) 0

def Admissible (u θ cap T K : ℝ) : Prop :=
  1 ≤ K ∧ ∀ r ∈ Icc 1 T,
    let Y := fun ω => (X.rise u r (X.localWidth u θ cap T K r) ω)^2
    Integrable (X.shortfall u r) X.law ∧ Integrable Y X.law ∧
    (∫ ω, X.shortfall u r ω ∂X.law) + Real.sqrt (∫ ω, Y ω ∂X.law) ≤ X.budget u θ T K r

end Diagram

end TetrominoDeposition.Ages
