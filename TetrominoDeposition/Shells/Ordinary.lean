/-
Le Chen. Ordinary support and the line writer’s layer interfaces. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Contenders

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells

open Graphical (Counts regular)

/-- A deterministic support condition for event readers. No assumption
that this set itself belongs to the coordinate sigma algebra. -/
def RegularAxis (X : Cell.AxisZ) : Prop :=
  ∃ (n m : Counts) (b c : Cell.Bits), regular n ∧ regular m ∧
    X = (Cell.storeField (Cell.fieldOf n b), Cell.storeField (Cell.fieldOf m c))

/-- The finite search condition on a realization, for each starting
site and fixed pair of layers. -/
def FiniteSearch (X : Cell.AxisZ) : Prop :=
  ∀ o a b i, {p : History | p.Across X o a b ∧ p.start = i}.Finite

/-- Line input. Subpaths use the original records and the same option. -/
def Cutting (X : Cell.AxisZ) : Prop :=
  (∀ (p : History) o, p.Valid X o → ∀ a b, IsLayer o a → IsLayer o b →
    p.Within a b → (p.restrict a b).Across X o a b ∧
    ∀ c ∈ Icc a b, (p.restrict a b).site c = p.site c) ∧
  (∀ (p : History) o, p.Valid X o → ∀ c, p.On o c →
    (p.restrict p.first c).join (p.restrict c p.last) = p) ∧
  ∀ (p q : History) o, p.Valid X o → q.Valid X o → p.last = q.first →
    p.finish = q.start → (p.join q).Across X o p.first q.last ∧
    (p.join q).reward = p.reward + q.reward ∧
    (p.join q).restrict p.first p.last = p ∧ (p.join q).restrict q.first q.last = q

/-- Line input for ordinary paths. The continuation comparison uses
the same terminal reward and permits different starting lists. -/
def Planarity (X : Cell.AxisZ) : Prop :=
  ∀ a b : Layer,
    let P := fun p : History => p.Across X none a b
    (∀ p q, P p → P q → p.start ≤ q.start → q.finish ≤ p.finish →
      ∃ c, p.MeetsAt q none c) ∧
    ∀ right initial terminal,
      (Attained P (SplitPrice initial terminal) →
        {p | Winner P (SplitPrice initial terminal) p}.Finite →
        ∃ p, Extreme P right initial terminal p) ∧
      ∀ other p q, Extreme P right initial terminal p → Extreme P right other terminal q →
        ∀ c, p.MeetsAt q none c → p.restrict c b = q.restrict c b

end TetrominoDeposition.Shells
