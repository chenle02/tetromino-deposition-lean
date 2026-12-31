/-
Le Chen. T:sh-order, I10f. Repeated certificates in P:sh-bar-count IV.1. Book, Chapter
20. L:tt-repeat and E:tt-repeat in Chapter 16. Statement only.
-/
module

public import TetrominoDeposition.Sh.UprightSlabCostsTarget

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh.Upright

open Graphical Shells Shells.Variables

universe u

/-- The empty piece has cost zero. At a launch the two faces are
different layers even when the path stays at the source. -/
def BarrierAtMost (v h : ℝ) (p : History) : Prop :=
  0 ≤ h ∧ ∀ c d, p.On none c → p.On none d → c ≤ d → cost v (p.restrict c d) ≤ h

/-- A connection within J, tested on all layers. Take J = univ for
the unrestricted minimum. A missing connection fails every finite test. -/
def BarrierLink (v h : ℝ) (a b : Layer) (A B J : Set ℤ) (n : Counts) : Prop :=
  ∃ p, path n a b p ∧ p.start ∈ A ∧ p.finish ∈ B ∧ p.Confined none J ∧
    BarrierAtMost v h p

/-- E:tt-repeat with bar rewards. The multiplier is chosen before η.
The onset in s is common to all translates, endpoint sets, testing
intervals, boundary faces and realizations of the clocks. -/
def RepeatedBarriers (S : Scales) (v : ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 1 ≤ C ∧
    ∀ η D D' ε : ℝ, 0 < η → 0 ≤ D → 0 ≤ D' → 0 < ε →
      ∃ s₁ : ℝ, S.t₀ ≤ s₁ ∧ ∀ s : ℝ, s₁ ≤ s →
        ∀ (e : Time) (a b : Layer), panel e 1 s a b →
        ∀ (z : ℝ) (A B J : Set ℤ), A.Nonempty → B.Nonempty →
          A ⊆ siteWindow z (D*S.W s) → B ⊆ siteWindow z (D*S.W s) →
          J.OrdConnected → A ⊆ J → B ⊆ J → J ⊆ siteWindow z (D'*S.W s) →
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (N : Ω → Counts), Clocks P N →
          let h := η*S.B s
          let E := {ω | ¬ BarrierLink v (C*h) a b A B univ (N ω)}
          let F := {ω | ¬ BarrierLink v h a b A B J (N ω)}
          NullMeasurableSet E P ∧ NullMeasurableSet F P ∧ P.real E ≤ P.real F ^ k + ε

end TetrominoDeposition.Sh.Upright

namespace TetrominoDeposition.Sh

open Shells Shells.Variables

/-- The estimate of IV.1 from the weighted path interface, deterministic
support bounds and the simultaneous cost comparison of III.3. -/
def UprightRepeat.{u} : Prop :=
  UprightPaths.{u} → ∀ (S : Scales) (g : ℝ → ℝ), Dual.Standing S g → 0 ≤ g 0 →
    Upright.SupportBounds S g → Upright.SlabCosts.{u} S g →
    Upright.RepeatedBarriers.{u} S (g 0)

end TetrominoDeposition.Sh
