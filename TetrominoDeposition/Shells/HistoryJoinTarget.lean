/-
Le Chen. Connections at one scale and longer connections, as histories on the stored
axis. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Ring.Join.Target
public import TetrominoDeposition.Shells.AxisShiftTarget
public import TetrominoDeposition.Shells.ReaderTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Shells

open Cell (AxisZ)
open Graphical (Counts)

/-- An ordinary path between two prescribed layers and sites at cost at most K. -/
def Connected (X : AxisZ) (v : ℝ) (a b : Layer) (x y : ℤ) (K : ℝ) : Prop :=
  ∃ p : History, p.Across X none a b ∧ p.start = x ∧ p.finish = y ∧ p.cost v ≤ K

/-- L:tt-join in the window [e,e+Dt] of backward time, for every real e.
Paths are read on the original samples, as in `LineInput`: the coordinate
sigma algebra on the axis does not see their regularity. -/
def ShortJoin {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → AxisZ)
    (B : ℝ → ℝ) (v : ℝ) : Prop :=
  ∀ D : ℝ, 1 ≤ D → ∃ C k : ℝ, 0 < C ∧ 0 < k ∧
    ∀ e z u t : ℝ, 1 ≤ u → C * u^k ≤ t →
      P.real {w | ¬ ∀ (a b : Layer) (x y : ℤ), IsLayer none a → IsLayer none b →
        e ≤ time a → time b ≤ e + D * t → t/2 ≤ time b - time a → time b - time a ≤ 2 * t →
        |(x:ℝ) - z| ≤ D * B t ^ 2 → |(y:ℝ) - z| ≤ D * B t ^ 2 →
        Connected (f w) v a b x y (C * B t * u^k)} ≤ C * Real.exp (-u)

/-- L:tt-long-join on an interval of duration Mr from any real time e. -/
def LongJoin {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → AxisZ)
    (B : ℝ → ℝ) (v : ℝ) : Prop :=
  ∀ D : ℝ, 1 ≤ D → ∃ C c ν r₁ : ℝ, 0 < C ∧ 0 < c ∧ 0 < ν ∧
    ∀ e r M z₁ z₂ : ℝ, r₁ ≤ r → 1 ≤ M → |z₁ - z₂| ≤ D * M * B r ^ 2 →
      P.real {w | ¬ ∀ (a b : Layer) (x y : ℤ), IsLayer none a → IsLayer none b →
        time a = e → time b = e + M * r →
        |(x:ℝ) - z₁| ≤ B r ^ 2 → |(y:ℝ) - z₂| ≤ B r ^ 2 →
        Connected (f w) v a b x y (C * M * B r)} ≤ C * Real.exp (-(c * M^ν))

/-- Both connections on the two-sided axis, from the passage dictionary,
the changes of origin and the joins of forward clocks. -/
def HistoryJoinSupply.{u} : Prop :=
  PassageAgreement → AxisShift.{u} → Ring.Joins.{u} →
  ∀ α : unitInterval, 0 < (α:ℝ) →
    ∀ (B : ℝ → ℝ) (t₀ a b R : ℝ), Ring.Join.Ratios B t₀ a b R →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks α P N M →
        let h := Cell.stored N M
        let f := Prod.map h h
        let v := Cell.velocity P N (Cell.marks ∘ M) 0
        Ring.Join.Directions.{u} α v B →
          ShortJoin (P.prod P) f B v ∧ LongJoin (P.prod P) f B v

end TetrominoDeposition.Shells
