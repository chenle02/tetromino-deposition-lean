/-
Le Chen. Joining prescribed sites and controlling many terminals. Book, Chapter 14. Physical
units at fixed positive fraction.
-/
module

public import TetrominoDeposition.Cell.VelocityRunTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

def joinFailure {Ω : Type*} (N : Ω → Counts) (M : Ω → Bits) (t s : Time)
    (x y : ℤ) (c : ℝ) :=
  {ω | ¬ ∃ k ∈ weightsAt (N ω) (marks (M ω)) t (t+s) x y, c ≤ (k:ℝ)}

end Chord

open Chord

/-- L:power-prescribed in physical units. Conditional on the margin
from ChordGeometry and the tail from ScoreEnvelope. The cutoff is
uniform in all tail parameters for fixed q. Both sites are prescribed. -/
def Prescribed.{v} : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
      let v := velocity P N (marks ∘ M)
      ∀ a c q : ℝ, 0 < a → 0 < c → 8 ≤ q →
        leftRate v a < (α:ℝ) →
        (∀ d ∈ Ioc (0:ℝ) 1, leftRate v a+c*d^2 ≤ leftRate v (a+d)) →
        ∀ᶠ T : ℝ in atTop,
          ∀ H : TailParameters, H.Valid → H.τ+H.ε ≤ 1 → 1/8 ≤ piecePower H →
            H.K ∈ usable P N M H a q →
            ∀ (t s : Time) (w e E : ℝ),
              |w| < a → T^(-(3:ℝ)/1000) ≤ edgeDist a w →
              T^((89:ℝ)/100) ≤ (s:ℝ) → (s:ℝ) ≤ 3*T →
              T^((44:ℝ)/100) ≤ e → e ≤ T^((51:ℝ)/100) →
              0 ≤ E → E ≤ T^((51:ℝ)/100) → E ≤ T^((5:ℝ)/1000)*e →
              ∀ x y : ℤ, tiltLoss v a s ((x:ℝ)-y) w ≤ E →
                let F := joinFailure N M t s x y (bestValue v a s ((x:ℝ)-y) - 54*e)
                NullMeasurableSet F P ∧
                  P.real F ≤ 4000*(pieceBound H v a w s e E)^q + T^(-10*q)

/-- L:power-many, conditional on the same endpoint and tail controls.
All incoming scores on one deterministic closed interval of sites.
The tests can be made on any deterministic time interval. -/
def ManyTerminals.{v} : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
      let v := velocity P N (marks ∘ M)
      ∀ a c q : ℝ, 0 < a → 0 < c → 8 ≤ q →
        leftRate v a < (α:ℝ) →
        (∀ d ∈ Ioc (0:ℝ) 1, leftRate v a+c*d^2 ≤ leftRate v (a+d)) →
        ∀ᶠ T : ℝ in atTop,
          ∀ H : TailParameters, H.Valid → H.τ+H.ε ≤ 1 → 1/8 ≤ piecePower H →
            H.K ∈ usable P N M H a q →
            ∀ (t s : Time) (w e : ℝ),
              |w| < a → T^(-(3:ℝ)/1000) ≤ edgeDist a w →
              T^((96:ℝ)/100) ≤ (s:ℝ) → (s:ℝ) ≤ 2*T →
              T^((48:ℝ)/100) ≤ e → e ≤ T^((51:ℝ)/100) →
              ∀ X : ℝ,
                let W : Window := ⟨(t,t+s),le_self_add⟩
                let F := {ω | ∃ z : ℤ, (z:ℝ) ∈ Icc X (X + width v a s w e) ∧
                  (s:ℝ)*v w + 56*e < lineScore (N ω) (marks (M ω)) z W .output w}
                NullMeasurableSet F P ∧
                  P.real F ≤ (10000000*(envelope H v a w s e/e))^q + T^(-5*q)

/-- Conditional fixed-fraction estimates on a single line. -/
def PrescribedAndMany.{v} : Prop := Prescribed.{v} ∧ ManyTerminals.{v}

end TetrominoDeposition.Cell
