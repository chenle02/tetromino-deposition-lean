/-
Le Chen. Ranges and costs on subintervals of ordinary paths. Book, Chapter 16
(L:tt-ordinary). It supplies the inputs `Diameter.Ordinary` and `Interior.PairControl`.
-/
module

public import TetrominoDeposition.Shells.Interior.InteriorLine
public import TetrominoDeposition.Shells.Interior.SlabCost

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Shells

open Cell (AxisZ)
open Diameter (RangeCost)
open Graphical (Counts)
open Variables (Scales)

/-- The cost of p is within e of every path between the same layers from the
same start. For a prescribed end, at distance at most r from the start, only
paths with that end compete. -/
def Nearly (X : AxisZ) (c d : Layer) (v r e : ℝ) (p : History) : Prop :=
  p.Across X none c d ∧
    ((∀ q : History, q.Across X none c d → q.start = p.start → p.cost v ≤ q.cost v + e) ∨
      (|(p.finish : ℝ) - p.start| ≤ r ∧
        ∀ q, Endpoints X none c d p.start p.finish q → p.cost v ≤ q.cost v + e))

/-- The conclusions on one realization, at once for all D and s that pass the
size test, all intervals in [a,a+T] with either layer at each end, all starts
near y and all prescribed ends. -/
def Controlled (S : Scales) (v K C : ℝ) (k n : ℕ) (a T : ℝ) (y : ℤ) (u : ℝ) (X : AxisZ) : Prop :=
  ∀ D s : ℝ, 1 ≤ D → S.t₀ ≤ s →
    let L := u + Real.log (2 + T/s) + Real.log (2 + D)
    C*L^n ≤ s →
    ∀ c d, IsLayer none c → IsLayer none d → a ≤ time c → time d ≤ a+T →
      let q := time d - time c
      s ≤ q → ∀ i : ℤ, |(i : ℝ) - y| ≤ D*S.W T →
        (∃ m : ℝ, LeastCost (fun p => p.Across X none c d ∧ p.start = i) v ↑m) ∧
        (∀ j : ℤ, |(j : ℝ) - i| ≤ K*S.W q →
          ∃ m : ℝ, LeastCost (Endpoints X none c d i j) v ↑m ∧ |m| ≤ C*L^k*S.B q) ∧
        ∀ p : History, p.start = i → Nearly X c d v (K*S.W q) (K*S.B s) p →
          RangeCost S v s (C*L^k) p

/-- L:tt-ordinary. The exponent n of the size test beats the exponent k of the
bounds at the rate 1-2b, as the book requires. -/
def Intervals {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → AxisZ)
    (S : Scales) (v : ℝ) : Prop :=
  ∀ K : ℝ, 1 ≤ K → ∃ (C : ℝ) (k n : ℕ), 1 ≤ C ∧ 1 ≤ k ∧ (k : ℝ) < n*(1-2*S.b) ∧
    ∀ (a T : ℝ) (y : ℤ) (u : ℝ), S.t₀ ≤ T → 1 ≤ u →
      P.real {ω | ¬ Controlled S v K C k n a T y u (f ω)} ≤ C*Real.exp (-u)

/-- H09. The only estimate assumed is the cost comparison P:tt-cost on the same
clocks, with the same velocity and scale. -/
def OrdinarySupply.{u} : Prop :=
  ∀ (α : unitInterval), 0 < α →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Cell.Bits), MarkedClocks α P N B →
      let h := Cell.stored N B
      let f := Prod.map h h
      let v := Cell.velocity P N (Cell.marks ∘ B)
      ∀ S : Scales, S.Physical v → Interior.Costs (P.prod P) f S v →
        Intervals (P.prod P) f S (v 0) ∧ Diameter.Ordinary (P.prod P) f S (v 0) ∧
          Interior.PairControl (P.prod P) f S (v 0)

end TetrominoDeposition.Shells
