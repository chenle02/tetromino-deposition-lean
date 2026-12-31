/-
Le Chen. L:transpose, the one-time duality. Statement only. Book, Chapter 5, E:transpose and
L:transpose; the matrix is E:launch-matrix in Chapter 2. The second process sends values from
the rows to the columns.
-/
module

public import TetrominoDeposition.Ring.SpeedTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Later.Transpose

open Graphical _root_.TetrominoDeposition.Ring

variable {L : ℕ}

/-- The max-plus matrix of one launch, E:launch-matrix. In a row x = a + j of the footprint the
entry at z is the largest weight of a contact offset c with a + c = z. Every other row is an
identity row. The value ⊥ is the -∞ of the book. -/
def launchMatrix (a : Letter L) (x z : ZMod L) : WithBot ℤ := by
  classical
  exact if ∃ j ∈ footprint a.2, a.1 + (j : ZMod L) = x then
    ((footprint a.2 ×ˢ readers a.2).filter fun p : ℤ × ℤ =>
      a.1 + (p.1 : ZMod L) = x ∧ a.1 + (p.2 : ZMod L) = z).sup
        fun p => ((weight a.2 p.1 p.2 : ℤ) : WithBot ℤ)
  else if x = z then 0 else ⊥

variable [NeZero L]

/-- One step of the second process: η'(z) = max over x of η(x) + M(x, z). -/
def columnStep (η : ZMod L → WithBot ℤ) (a : Letter L) (z : ZMod L) : WithBot ℤ :=
  Finset.univ.sup fun x => η x + launchMatrix a x z

/-- The second process starts with 0 at the origin and -∞ elsewhere. -/
def seed (z : ZMod L) : WithBot ℤ := if z = 0 then 0 else ⊥

/-- The second process after the launches of a word, in chronological order. -/
def columns (w : List (Letter L)) : ZMod L → WithBot ℤ := w.foldl columnStep seed

/-- The largest value of the second process, an integer by the second clause of OneTimeDuality. -/
def columnMax (w : List (Letter L)) : ℤ := (Finset.univ.sup (columns w)).unbotD 0

/-- The first n launches of a stream. -/
def firstLaunches (z : ℕ → Letter L) (n : ℕ) : List (Letter L) := (List.range n).map z

/-- L:transpose. The first two clauses check the definitions: the matrix acts as the launch, and
the maximum is finite. The other two are identities of the laws at one count and at one time. -/
def OneTimeDuality.{u} : Prop :=
  ∀ (L : ℕ) [NeZero L] (μ : Measure Mark) [IsProbabilityMeasure μ], Admissible L μ →
    (∀ a : Letter L, Landing.width a.2 < L → ∀ (h : Surface L) (x : ZMod L),
      IsGreatest {q : ℝ | ∃ (z : ZMod L) (r : ℤ), launchMatrix a x z = r ∧ q = r + h z}
        (launch h a x)) ∧
    (∀ w : List (Letter L), Fits w →
      (columnMax w : WithBot ℤ) = Finset.univ.sup (columns w)) ∧
    ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P],
      (∀ Z : S → ℕ → Letter L, IID P (letterLaw L μ) Z → ∀ n : ℕ,
        IdentDistrib (fun ω => height (Z ω) n 0)
          (fun ω => (columnMax (firstLaunches (Z ω) n) : ℝ)) P P) ∧
      ∀ (N : S → Counts) (B : S → Marks) (A : SiteCounts L → ℕ → ZMod L),
        Inputs μ P N B → ClockLaw μ P N B A →
        let K := fun (ω : S) (t : Time) => total (sites L (N ω)) t
        let Z := fun (ω : S) (k : ℕ) => (A (sites L (N ω)) k, B ω (0, k))
        ∀ t : Time, IdentDistrib (fun ω => height (Z ω) (K ω t) 0)
          (fun ω => (columnMax (firstLaunches (Z ω) (K ω t)) : ℝ)) P P

end TetrominoDeposition.Later.Transpose
