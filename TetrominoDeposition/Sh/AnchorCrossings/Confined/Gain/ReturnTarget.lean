/-
Le Chen. Inputs of the square return argument. Book, Chapters 16 and 20. Statement only.
-/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Confined.Gain.Target
public import TetrominoDeposition.Sh.AnchorInverseTarget
public import TetrominoDeposition.Sh.AnchorSpatialMomentsTarget
public import TetrominoDeposition.Shells.Diameter.Panels

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set

namespace TetrominoDeposition.Sh.Crossing.Confined

open Graphical Shells
open Cell (AxisZ)
open Variables (Scales)
open Refill (cost)

universe u

/-- A common positive cost for every path from a full bin, with free end. -/
def Shortfall : Prop :=
  ∀ (g : ℝ → ℝ) (S : Scales), Cuts.Speed.{u} g → S.Physical g →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N →
      let f := Cell.stored N (fun _ => full)
      ∃ δ t₁ c : ℝ, 0 < δ ∧ S.t₀ ≤ t₁ ∧ 0 < c ∧ ∀ t : ℝ, t₁ ≤ t → ∀ (a : ℝ) (y : ℤ),
        c ≤ (P.prod P).real {w | ∀ q : History, Diameter.panel a t (Prod.map f f w) q →
          |(q.start:ℝ)-y| ≤ S.W t → δ*S.B t ≤ cost (g 0) q}

/-- Every subpath costs at most r. Include the empty subpath. -/
def Peak (v r : ℝ) (p : History) : Prop :=
  0 ≤ r ∧ ∀ a b, p.On none a → p.On none b → a ≤ b → cost v (p.restrict a b) ≤ r

/-- The start belongs to A and the end belongs to B. The path stays in J.
Take J = univ for the unrestricted test. -/
def Connects (v a s r : ℝ) (A B J : Set ℤ) (X : AxisZ) : Prop :=
  ∃ p : History, Diameter.panel a s X p ∧ p.start ∈ A ∧ p.finish ∈ B ∧
    p.Confined none J ∧ Peak v r p

/-- E:tt-repeat. The multiplier depends on k and precedes the tolerances,
the radii, the duration, the translate and the sets. -/
def SquareRepeat : Prop :=
  ∀ (g : ℝ → ℝ) (S : Scales), Cuts.Speed.{u} g → S.Physical g →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N →
      let f := Cell.stored N (fun _ => full)
      ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 1 ≤ C ∧
        ∀ η D D' ε : ℝ, 0 < η → 0 < D → D ≤ D' → 0 < ε → ∃ s₁ : ℝ, S.t₀ ≤ s₁ ∧
          ∀ s : ℝ, s₁ ≤ s → ∀ (a z : ℝ) (A B J : Set ℤ), A.Nonempty → B.Nonempty →
            A ⊆ siteWindow z (D*S.W s) → B ⊆ siteWindow z (D*S.W s) →
            J.OrdConnected → A ⊆ J → B ⊆ J → J ⊆ siteWindow z (D'*S.W s) →
            let h := η*S.B s
            let E := {w | ¬ Connects (g 0) a s (C*h) A B univ (Prod.map f f w)}
            let F := {w | ¬ Connects (g 0) a s h A B J (Prod.map f f w)}
            (P.prod P).real E ≤ (P.prod P).real F ^ k + ε

/-- The full-bin shortfall from Q9 and Q10. -/
def ShortfallFromMoments : Prop :=
  AnchorSpatialMoments.{u} → AnchorInverseScale.{u} → Shortfall.{u}

/-- The repeated-certificate estimate from the simultaneous cost comparison. -/
def RepeatFromCosts : Prop :=
  AnchorSlabCosts.{u} → SquareRepeat.{u}

/-- Supply L:tt-return for the square. V2 controls the single-bin penalty. -/
def ReturnFromInputs : Prop :=
  AnchorSlabCosts.{u} → AnchorInverseScale.{u} → SquareRepeat.{u} → Shortfall.{u} →
    SquareReturn.{u}

end TetrominoDeposition.Sh.Crossing.Confined
