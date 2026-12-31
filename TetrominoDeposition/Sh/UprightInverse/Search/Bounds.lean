/-
Le Chen. I9c. The simultaneous penalty is at terminal time T. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightInverse.Search.Flat

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
namespace TetrominoDeposition.Sh.Upright.Inverse.Search
open Graphical
universe u

def inverseExcess (n : Counts) (s : Time) (J : Set ℤ) (v B z : ℝ) : Prop :=
  ∃ r : Time, r ≤ s ∧ ∃ y ∈ J, ∃ (x : ℤ) (q : ℝ),
    best (3/4) n full r s x y = ↑q ∧
    z * B < q - ((s : ℝ) - r) * v + |(x : ℝ) - y| / (2 * B)

/-- Only the two bounds actually used, at a given clock space. -/
def TailBounds {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (N : Ω → Counts) (v : ℝ) (b : ℝ → ℝ) (C c t₀ : ℝ) : Prop :=
  ∀ T : Time, t₀ ≤ (T : ℝ) → ∀ z : ℝ, 1 ≤ z →
    (∀ J : Set ℤ, (∀ i ∈ J, ∀ j ∈ J, |(i : ℝ) - j| ≤ 2 * (b T)^2) →
      P.real {ω | inverseExcess (N ω) T J v (b T) z} ≤ C * Real.exp (-(c*z))) ∧
    P.real {ω | z * b T < (T : ℝ) * v - run (3/4) (N ω) full 0 0 T 0} ≤
      C * Real.exp (-(c*z))

def MeanBound (v : ℝ) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N → ∀ t : Time, Integrable (field N t 0 0) P ∧
      (∫ ω, field N t 0 0 ω ∂P) ≤ (t:ℝ)*v

end TetrominoDeposition.Sh.Upright.Inverse.Search
