/-
Le Chen. Two starts, steering, a bounded multiplier and comparison of ages. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.PathTest
public import TetrominoDeposition.Cell.FreshTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ages

open Graphical

open Cell

namespace Diagram

variable {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω)

/-- Read just the two marked streams up to the specified physical duration. -/
def record (r : ℝ) (ω : Ω) : ClockField :=
  through (fun _ => X.physical r) (fieldOf (X.N ω) (X.B ω))

def GoodStart (c C u r D w : ℝ) (Z : Ω → ℤ) : Prop :=
  Integrable (fun ω => (Z ω : ℝ)) X.law ∧
  (∀ᵐ ω ∂X.law, ∃ q, X.HasScore 0 r u (Z ω) 0 ω q) ∧
  ∀ z : ℝ, 1 ≤ z →
    X.law.real {ω | z*w < |(Z ω : ℝ) - ∫ v, (Z v : ℝ) ∂X.law|} +
    X.law.real {ω | ∃ q, X.HasScore 0 r u (Z ω) 0 ω q ∧ z*D < r*X.speed u - q}
      ≤ C * Real.exp (-c*z)

/-- The two starts are selected on the same slab. A measurable rule
on its clock record can be used again on a translated fresh slab. -/
def TwoStarts (c C u r D w : ℝ) : Prop :=
  ∃ L R : ClockField → ℤ, Measurable L ∧ Measurable R ∧
    let U := L ∘ X.record r
    let V := R ∘ X.record r
    let gap := ∫ ω, ((V ω : ℝ) - U ω) ∂X.law
    (∀ᵐ ω ∂X.law, U ω ≤ V ω) ∧ c*w ≤ gap ∧ gap ≤ C*w ∧
    X.GoodStart c C u r D w U ∧ X.GoodStart c C u r D w V

/-- A deterministic centre and duration. Success is tested separately
for each prescribed site. The duration can exceed the horizon. -/
def Steering (C u r D w : ℝ) : Prop :=
  ∃ τ ∈ Icc 0 (C*(r+D)), ∃ a : ℤ, (u = 0 → a = 0) ∧
    ∀ x : ℤ, |(x : ℝ) - a| ≤ w →
      3/4 ≤ X.law.real {ω | ∃ q, X.HasScore 0 τ u x 0 ω q ∧ τ*X.speed u - C*D ≤ q}

def OneHorizon (c C u θ cap T : ℝ) : Prop :=
  ∀ K : ℝ, 1 ≤ K → ∀ r ∈ Icc 1 T,
    let D := X.budget u θ T K r
    let h := X.localSlope u θ cap T K r
    let w := X.localWidth u θ cap T K r
    0 < h ∧ IsGreatest (X.feasible u cap r D) h ∧
    (h < cap → r * X.curvature u h = D) ∧ w ≤ C*(r+D) ∧
    (∀ p ∈ Icc 1 r,
      let R := w / X.localWidth u θ cap T K p
      (r/p)^θ ≤ R ∧ R ≤ r/p) ∧
    (X.Admissible u θ cap T K →
      (∃ ξ : ℝ, (u = 0 → ξ = 0) ∧ X.Tails c C u r h D ξ) ∧
      (h < cap → X.TwoStarts c C u r D w) ∧ X.Steering C u r D w)

/-- Least admissible dyadic, with all three comparisons at r = T. -/
def Multiplier (C u θ cap T : ℝ) : Prop :=
  ∃ n : ℕ, IsLeast {m : ℕ | X.Admissible u θ cap T (2^m)} n ∧
    let K : ℝ := 2^n
    K ≤ C ∧
    X.budget u θ T K T ∈ Icc (X.envelope u θ T) (C * X.envelope u θ T) ∧
    X.localSlope u θ cap T K T ∈ Icc (X.slope u θ cap T) (C * X.slope u θ cap T) ∧
    X.localWidth u θ cap T K T ∈ Icc (X.width u θ cap T) (C * X.width u θ cap T)

/-- The young process starts at t−T in the old diagram. -/
def Comparison (C u θ cap T : ℝ) : Prop :=
  ∀ t : ℝ, T ≤ t →
    X.envelope u θ T ≤ C * T^θ * (1 + X.fluct t u) ∧
    X.ageDistance u t T ≤ C * X.slope u θ cap T

def Horizons (a θ cap c C : ℝ) : Prop :=
  ∀ u : ℝ, |u| ≤ a →
    (∀ T : ℝ, 1 ≤ T →
      T^θ ≤ X.envelope u θ T ∧ X.envelope u θ T ≤ C * Real.sqrt T ∧
      X.OneHorizon c C u θ cap T ∧ X.Multiplier C u θ cap T ∧
      X.Comparison C u θ cap T) ∧
    ∀ᶠ T in atTop, X.slope u θ cap T < cap

end Diagram

end TetrominoDeposition.Ages
