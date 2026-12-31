/-
Le Chen. T:sh-order, I13 R4. L:sh-i13. Nested tests. Adapted from Sh.Refill.Schedule
(SQ2). Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofMesh
public import TetrominoDeposition.Sh.UprightRefillProofGiven
public import TetrominoDeposition.Sh.UprightRefillProofTwoWidths
public import TetrominoDeposition.Sh.UprightRefillProofNestedEvent

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill
open Graphical Shells Anchor Exchange Cuts
open Shells.Variables (Scales radius)
universe u v

/-- Constants after the regularity and replacement estimates and before
the choice of slack or separation of radii. -/
structure Schedule where
  v : ℝ
  D₀ : ℝ
  w : ℝ
  D : ℝ
  C₁ : ℝ
  C₃ : ℝ
  δ : ℝ
  C : ℝ
  C₆ : ℝ
  C₇ : ℝ
  width : 0 < w
  margin : 30 ≤ D
  margin₀ : D₀+4 ≤ D
  margin₁ : C₁+4 ≤ D
  motion : 0 < δ
  cost : 10 ≤ C

namespace Schedule

open Shells.Variables (Scales radius)

variable {Ω : Type u} [MeasurableSpace Ω] (s : Schedule)
  (S : Scales) (P : Measure Ω) (N : Ω → Counts) (d : Data)

def live (o : Cut) (m : Counts) (p : Bool → History) (j : ℕ) : Prop :=
  let Q := boxAt d S s.D o (radius j)
  Q.Original o m s.v s.D₀ s.C₁ s.δ (s.w/40) p ∧ Q.Works P N m s.v s.C₃ p ∧
    ∀ f n, Q.Fresh m f → Q.Filled m f n → Q.Pass n s.v s.C₃ p →
      Q.Encounter S n s.v s.C ∧ Q.Keep m n s.C₆ s.C₇ p

def tracked (ρ b₀ γ : ℝ) (k : ℕ) (first : ℕ → Index → Cell.AxisZ → ℝ≥0∞)
    (child : ℕ → Index → ℕ → Index → Cell.AxisZ → ℝ≥0∞) (ω : Ω) (X : Cell.AxisZ) : Prop :=
  ∀ o ∈ bulk d.n d.H ρ, ∀ p, WitnessPair d (N ω) o (cap b₀ d.n) p →
    ∀ j ∈ scales ρ d.n, s.live S P N d o (N ω) p j →
      ¬ Tests S d (N ω) o (radius j) s.D₀ γ γ s.w →
      let a := fun i => coord S o (radius i)
      1 ≤ first j (a j) X ∧ ∀ i ∈ scales ρ d.n, s.live S P N d o (N ω) p i →
        i+k ≤ j → 1 ≤ child j (a j) i (a i) X

def monitor (ρ ζ b₀ : ℝ) : Prop :=
  ∀ q : ℝ, 0 < q →
    ∃ (γ C : ℝ) (k : ℕ) (n₀ : ℝ), 0 < γ ∧ 0 ≤ C ∧ 0 < k ∧ 1 ≤ n₀ ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ d : Data, n₀ ≤ d.n → Regime S ρ ζ d →
      ∃ (μ : Measure Cell.AxisZ) (X : Ω × Ω → Cell.AxisZ), ∃ first child Out,
        MeasurePreserving X (P.prod P) μ ∧ Nested μ (scales ρ d.n) k C q (fun j => mesh S d ρ (radius j))
        first child Out ∧ ∀ᵐ w ∂P.prod P, s.tracked S P N d ρ b₀ γ k first child w.2 (X w)

end Schedule

end TetrominoDeposition.Sh.Upright.Refill
