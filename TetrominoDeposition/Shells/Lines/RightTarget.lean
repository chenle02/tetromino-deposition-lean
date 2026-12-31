/-
Le Chen. The right collection of boxes for given clocks, lines and seeds. On each panel
and for each line it has one box, and the level of the box is the test on the least cost up to
that panel, in the clocks changed by the collection itself. Three statements for the joined
theorem: the event is measurable, there is a right collection, and coupled systems have the
same one. This is an internal interface, not a statement. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Lines.Joint
public import TetrominoDeposition.Shells.Lines.Reach
public import TetrominoDeposition.Shells.Lines.Tubes

@[expose] public section
noncomputable section

open MeasureTheory Function Set

namespace TetrominoDeposition.Shells.Lines

open Cell (AxisZ Tag)
open Diameter (Region)
open Insertion

/-- The boxes of the lines l on the K panels, with the levels e. -/
def picked {I : Type} [DecidableEq I] {k₀ K : ℕ} (pick : Datum → ℕ → Bool → I)
    (l : Fin k₀ → Datum) (e : Fin k₀ → Fin K → Bool) : Finset I :=
  Finset.univ.image fun q : Fin k₀ × Fin K => pick (l q.1) q.2 (e q.1 q.2)

/-- The test at the panel n for one line: the least cost in its tube up to the panel n is
at most the target T. The sites y at the panel faces and T depend on the line. -/
def Test (a s v w g d t : ℝ) (y : Datum → ℕ → ℤ) (T : Datum → ℕ → ℝ) (l : Datum) (n : ℕ)
    (X : AxisZ) : Prop :=
  Reach a s v (tube w g d t l) (y l 0) n (y l n) ⌈v*(n*s)-T l n⌉ X

/-- J is a right collection for the clocks X, the lines l and the seeds u. -/
def Right {I : Type} [DecidableEq I] {k₀ : ℕ} (K : ℕ) (pick : Datum → ℕ → Bool → I)
    (test : Datum → ℕ → AxisZ → Prop) (read : Reader) (k : Request → Rule) (r : I → Request)
    (o : I → Origin) (X : Clock) (l : Fin k₀ → Datum) (u : Seeds I) (J : Finset I) : Prop :=
  ∃ e : Fin k₀ → Fin K → Bool, J = picked pick l e ∧
    ∀ i n, e i n = true ↔ test (l i) n (act read k r o X (u,J)).1

/-- The event is measurable in the clocks, the lines, the seeds and the collection. -/
def RightMeas.{u} : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (k₀ K : ℕ) (pick : Datum → ℕ → Bool → I)
    (a s v w g d t : ℝ) (y : Datum → ℕ → ℤ) (T : Datum → ℕ → ℝ) (read : Reader)
    (k : Request → Rule) (r : I → Request) (o : I → Origin),
    Sampling.{u} read k r → (∀ n e i, MeasurableSet {l | pick l n e = i}) →
    (∀ n, Measurable fun l => y l n) → (∀ n, Measurable fun l => T l n) →
      MeasurableSet {q : Clock × (Fin k₀ → Datum) × Seeds I × Finset I |
        Right K pick (Test a s v w g d t y T) read k r o q.1 q.2.1 q.2.2.1 q.2.2.2}

/-- The boxes of the panel n are in its open time interval, and the boxes of one line
do not meet the tube of another line. -/
def Placed {I : Type} {k₀ : ℕ} (K : ℕ) (pick : Datum → ℕ → Bool → I) (a s w g d t : ℝ)
    (r : I → Request) (o : I → Origin) (l : Fin k₀ → Datum) : Prop :=
  ∀ i, ∀ n < K, ∀ e x z, Inside (r (pick (l i) n e)).band (o (pick (l i) n e)) x z →
    x ∈ Ioo (a+n*s) (a+n*s+s) ∧ ∀ j, j ≠ i → z ∉ tube w g d t (l j) n

/-- When all collections apply, one of them is right. -/
def RightExists : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (k₀ K : ℕ) (pick : Datum → ℕ → Bool → I)
    (a s v w g d t : ℝ) (y : Datum → ℕ → ℤ) (T : Datum → ℕ → ℝ) (read : Reader)
    (k : Request → Rule) (r : I → Request) (o : I → Origin) (X : Clock)
    (l : Fin k₀ → Datum) (u : Seeds I), 0 ≤ s → Placed K pick a s w g d t r o l →
    (∀ e : Fin k₀ → Fin K → Bool, Applies read k r o (picked pick l e) X.1 u) →
      ∃ J, Right K pick (Test a s v w g d t y T) read k r o X l u J

/-- Systems with the same clocks on Q have the same right collections. -/
def RightShared : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (k₀ K : ℕ) (pick : Datum → ℕ → Bool → I)
    (a s v w g d t : ℝ) (y : Datum → ℕ → ℤ) (T : Datum → ℕ → ℝ) (read : Reader)
    (k : Request → Rule) (r : I → Request) (o : I → Origin) (Q : Region) (X Y : Clock)
    (l : Fin k₀ → Datum) (u : Seeds I) (J : Finset I), 0 ≤ s → Extraction read →
    (∀ i, 0 < (r i).band.span) →
    (∀ i x z, Inside (r i).band (o i) x z → x ∈ Ioo Q.lo Q.hi ∧ z ∈ Q.sites) →
    Q.lo ≤ a → a+K*s ≤ Q.hi → (∀ i, ∀ n < K, tube w g d t (l i) n ⊆ Q.sites) →
    Agree Q X.1 Y.1 → Applies read k r o J X.1 u → Applies read k r o J Y.1 u →
      (Right K pick (Test a s v w g d t y T) read k r o X l u J ↔
        Right K pick (Test a s v w g d t y T) read k r o Y l u J)

end TetrominoDeposition.Shells.Lines
