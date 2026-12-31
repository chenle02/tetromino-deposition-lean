/-
Le Chen. Statement only: L:mix-repeat (E:mix-56, repeating a change in a
box), L:mix-n-55 (E:mix-n-55-1, a return with a prescribed gain) and L:mix-a46 (a gain and a
loss in a box), with constants common to all fractions 0 < α ≤ 1. Every probability and every
"almost every" is for the law of the clocks of X. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.CostTarget
public import TetrominoDeposition.Mix.PathMotionTarget
public import TetrominoDeposition.Cell.AssociationTarget
public import TetrominoDeposition.Cell.LocalCoverTarget

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix

open Graphical (Time Route)
open Cell (Tag ClockField)
open Ages (Diagram)

/-- The sites at distance at most R from z. -/
def sitesNear (z R : ℝ) : Set ℤ := {i | |(i:ℝ) - z| ≤ R}

/-- The launches at the sites near z in the time interval (a, b]. -/
def spaceTime (a b : Time) (z R : ℝ) : Tag → Set Time :=
  fun p => {v | |(p.1:ℝ) - z| ≤ R ∧ v ∈ Ioc a b}

section OneDiagram

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- The path with the steps cs over the times w, whose earliest age is r, from the output x back to
the input y, with q launches. It is a `pieceOn` that keeps its steps. -/
def stepsOn (r : ℝ) (w : Set Time) (cs : List ℤ) (x y q : ℤ) (ω : S) : Prop :=
  ∃ (z q₁ q₂ : ℤ) (c₁ c₂ : List ℤ),
    Route (X.N ω) (Cell.marks (X.B ω)) (X.physical r) x (w ∩ Ioi (X.physical r)) c₁ z q₁ ∧
    Route (X.N ω) (Cell.marks (X.B ω)) (X.physical r) z (w ∩ {X.physical r}) c₂ y q₂ ∧
    cs = c₁ ++ c₂ ∧ q = q₁ + q₂

/-- The greatest cost of a piece of the path cs is at most K. A piece m lies between two ages
r' ≤ f', with either layer at each. The empty piece costs 0, so K is not negative. -/
def PeakAtMost (r f : ℝ) (w : Set Time) (cs : List ℤ) (x y : ℤ) (K : ℝ) (ω : S) : Prop :=
  0 ≤ K ∧ ∀ (r' f' : ℝ) (m : Set Time), r ≤ r' → r' ≤ f' → f' ≤ f → Between X r' f' m → m ⊆ w →
    ∀ (i j q₁ q₂ q₃ : ℤ) (c₁ c₂ c₃ : List ℤ), cs = c₁ ++ (c₂ ++ c₃) →
      stepsOn X f' ((w ∩ Ici (X.physical f')) \ m) c₁ x i q₁ ω → stepsOn X r' m c₂ i j q₂ ω →
        stepsOn X r ((w ∩ Iic (X.physical r')) \ m) c₃ j y q₃ ω → pathCost X (f' - r') q₂ ≤ K

/-- The book's Z_J ≤ K: a path from U at the age f back to W at the age r stays in J, and none of
its pieces costs more than K. Without a path in J the book's minimum is infinite. For J = univ this
is Z ≤ K. -/
def joinedIn (r f : ℝ) (U W J : Set ℤ) (K : ℝ) : Set S :=
  {ω | ∀ w, Between X r f w → ∃ x ∈ U, ∃ y ∈ W, ∃ (cs : List ℤ) (q : ℤ), stepsOn X r w cs x y q ω ∧
    Ring.Lift.seen x (Ring.Lift.visits x cs) ⊆ J ∧ PeakAtMost X r f w cs x y K ω}

/-- All pairs of sites of U are joined by paths in J that cost at most K. -/
def gainIn (r f : ℝ) (U J : Set ℤ) (K : ℝ) : Set S :=
  {ω | ∀ w, Between X r f w → ∀ x ∈ U, ∀ y ∈ U, ∃ (q : ℤ) (V : Set ℤ), pieceOn X r w x y q V ω ∧
    V ⊆ J ∧ pathCost X (f - r) q ≤ K}

/-- All paths from the output in U cost more than K. The other end is free. -/
def lossOn (r f : ℝ) (U : Set ℤ) (K : ℝ) : Set S :=
  {ω | ∀ w, Between X r f w → ∀ x ∈ U, ∀ (y q : ℤ) (V : Set ℤ), pieceOn X r w x y q V ω →
    K < pathCost X (f - r) q}

/-- The event E is, up to a null set, the measurable test F of the launches. The test is kept by an
added launch (up = true), or its complement is (up = false). -/
def ReadsAs (E : Set S) (up : Bool) (F : Set ClockField) : Prop :=
  let field := fun ω => Cell.fieldOf (X.N ω) (X.B ω)
  MeasurableSet F ∧ (∀ᵐ ω ∂X.law, ω ∈ E ↔ field ω ∈ F) ∧
    Cell.MonotoneByInsertion X.law X.α field up F

end OneDiagram

/-- **L:mix-repeat**, E:mix-56. The factor C depends on the number k of repetitions only: it comes
before η, the two widths and the error ε. The first age s₁ comes before the space, so it is common
to all fractions, intervals, centres and sets. -/
def UniformRepeat.{v} : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 1 ≤ C ∧
    ∀ η D D' ε : ℝ, 0 < η → 0 < D → D ≤ D' → 0 < ε → ∃ s₁ : ℝ, 1 ≤ s₁ ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (s A : ℝ), s₁ ≤ s → IsScale X s A →
        ∀ (e z : ℝ) (U W J : Set ℤ), 0 ≤ e → U.Nonempty → W.Nonempty →
          U ⊆ sitesNear z (D * A ^ 2) → W ⊆ sitesNear z (D * A ^ 2) →
          J.OrdConnected → U ⊆ J → W ⊆ J → J ⊆ sitesNear z (D' * A ^ 2) →
            NullMeasurableSet (joinedIn X e (e + s) U W univ (C * (η * A))) X.law ∧
            NullMeasurableSet (joinedIn X e (e + s) U W J (η * A)) X.law ∧
            X.law.real (joinedIn X e (e + s) U W univ (C * (η * A)))ᶜ ≤
              X.law.real (joinedIn X e (e + s) U W J (η * A))ᶜ ^ k + ε

/-- **L:mix-n-55**, E:mix-n-55-1. The path returns to its site y with a gain of at least H A. The
probability p and the first age t₁ depend on H only. -/
def UniformReturnGain.{v} : Prop :=
  ∀ H : ℝ, 0 < H → ∃ p t₁ : ℝ, 0 < p ∧ 1 ≤ t₁ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (t A : ℝ), t₁ ≤ t → IsScale X t A →
      ∀ (e : ℝ) (y : ℤ), 0 ≤ e →
        NullMeasurableSet {ω | Connects X e (e + t) y y (-(H * A)) ω} X.law ∧
        p ≤ X.law.real {ω | Connects X e (e + t) y y (-(H * A)) ω}

/-- **L:mix-a46**, test 1, the gain. All pairs within a A² of z are joined inside D A² at a cost of
at most -H A. The test reads the launches of that box only, and an added launch keeps it. -/
def UniformBoxGain.{v} : Prop :=
  ∀ a H : ℝ, 0 < a → 0 < H → ∃ D p t₁ : ℝ, a < D ∧ 0 < p ∧ 1 ≤ t₁ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (t A : ℝ), t₁ ≤ t → IsScale X t A →
      ∀ e z : ℝ, 0 ≤ e →
        let E := gainIn X e (e + t) (sitesNear z (a * A ^ 2)) (sitesNear z (D * A ^ 2)) (-(H * A))
        (∃ F, Cell.SpatialTest.IsLocal
          (spaceTime (X.physical e) (X.physical (e + t)) z (D * A ^ 2)) F ∧ ReadsAs X E true F) ∧
        p ≤ X.law.real E

/-- **L:mix-a46**, test 2, the loss. All paths that start within a A² of z cost more than H A, also
with a free end. The test is decreasing, and in general it is not local. -/
def UniformBoxLoss.{v} : Prop :=
  ∀ a H : ℝ, 0 < a → 0 < H → ∃ p t₁ : ℝ, 0 < p ∧ 1 ≤ t₁ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (t A : ℝ), t₁ ≤ t → IsScale X t A →
      ∀ e z : ℝ, 0 ≤ e →
        let E := lossOn X e (e + t) (sitesNear z (a * A ^ 2)) (H * A)
        (∃ F, ReadsAs X E false F) ∧ p ≤ X.law.real E

/-- L:mix-repeat from the cost bounds of C6. The redraw bound (L:mix-redraw) and the comparison of
certificates (L:tt-certs) are proved, so they are not inputs. -/
def RepeatSupply.{v} : Prop :=
  UniformScale.{v} → UniformPowerRatio.{v} → UniformCosts.{v} → UniformRepeat.{v}

/-- L:mix-n-55. The displacement gives E:mix-10 and, with the power ratio, E:mix-44. -/
def ReturnGainSupply.{v} : Prop :=
  UniformScale.{v} → UniformPowerRatio.{v} → UniformDisplacement.{v} → UniformShortfall.{v} →
    UniformMotion.{v} → UniformJoins.{v} → UniformRepeat.{v} → UniformReturnGain.{v}

/-- L:mix-a46, gain. Only this half needs the return. -/
def BoxGainSupply.{v} : Prop :=
  UniformScale.{v} → UniformPowerRatio.{v} → UniformMotion.{v} → UniformJoins.{v} →
    UniformReturnGain.{v} → UniformBoxGain.{v}

/-- L:mix-a46, loss. It does not use the return, as L:mix-inside needs. -/
def BoxLossSupply.{v} : Prop :=
  UniformScale.{v} → UniformPowerRatio.{v} → UniformShortfall.{v} → UniformMotion.{v} →
    UniformBoxLoss.{v}

end TetrominoDeposition.Mix
