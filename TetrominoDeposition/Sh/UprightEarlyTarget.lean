/-
Le Chen. T:sh-order, I12b. B2 of P:sh-bar-exchange through early exclusion. Book, Chapter
20. The common range and encounter convention adapt Sh.CutMassTarget. Statement only.
-/
module

public import TetrominoDeposition.Sh.UprightFamilyTarget
public import TetrominoDeposition.Sh.UprightOrdinaryTarget

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh.Upright.Cuts

open Graphical (Counts Time Clocks good)
open Shells
open Shells.Variables (Scales)
open Anchor (pre post layer Span)

universe u

def eta (S : Scales) : ℝ := min S.a (1 - 2*S.b)

/-- Reference size n, horizon H, gap exponent a and the two classes.
The right class has one site with offer zero. -/
structure Data where
  n : ℝ
  H : Time
  a : ℝ
  list : Ordered.Offers

namespace Data

variable (d : Data)

/-- E:sh-cuts-1. Testing each difference gives both the gap and the span. -/
def Allowed (S : Scales) (C₀ c₀ : ℝ) : Prop :=
  1 ≤ d.n ∧ d.n ≤ (d.H : ℝ) ∧ (d.H : ℝ) ≤ d.n ^ C₀ ∧
  d.a ∈ Icc 0 (eta S / 4) ∧ (d.list.j = 0 ∨ ∃ k, d.list.site k = 0) ∧
  ∀ k, d.list.site k < d.list.j ∧
    c₀ * d.n ^ (-d.a) * S.W d.n ≤ (d.list.j : ℝ) - d.list.site k ∧
    (d.list.j : ℝ) - d.list.site k ≤ C₀ * d.n ^ d.a * S.W d.n

def starts (i : ℤ) : Prop := i = d.list.j ∨ ∃ k, i = d.list.site k

/-- Reach uses every layer of every ordinary trajectory. The second
maximum permits arbitrary subintervals, including both faces of one ring. -/
def Sizes (m : Counts) (K J : ℝ) : Prop :=
  IsGreatest {x | ∃ p, path m (pre d.H) (pre 0) p ∧ d.starts p.start ∧
    ∃ c, p.On none c ∧ x = |(p.site c : ℝ)|} K ∧
  IsGreatest {j | ∃ a b, Span a b ∧ pre d.H ≤ a ∧ b ≤ post 0 ∧
    ∃ p, path m a b p ∧ |(p.start : ℝ)| ≤ K + 5 ∧ j = (decisions p : ℝ)} J

/-- The port samples rational probes and allows the wider graphical
chains. Its variables are also controlled in the tail assertion. -/
def portSize (m : Counts) : ℝ :=
  Bar.reachVal m Bar.edgeMarks d.H d.H (uprightOffers d.list) +
    Bar.stepsVal m Bar.edgeMarks d.H d.H (uprightOffers d.list)

def offers (left : Bool) : Price :=
  if left then Free d.list.site d.list.offer
  else Free (m := 1) (fun _ => d.list.j) (fun _ => 0)

def near (m : Counts) (left : Bool) (h : ℝ) (p : History) : Prop :=
  contender m (pre d.H) (pre 0) (d.offers left) h p

/-- A single common layer ends both prefixes, including the layer itself. -/
def encounter (m : Counts) (h t : ℝ) (x : ℤ) : Prop :=
  t ∈ Ioo 0 (d.H : ℝ) ∧ ∃ e : Bool,
    let c := layer (d.H - t.toNNReal, e)
    ∃ p q, d.near m true h p ∧ d.near m false h q ∧
      p.site c = x ∧ |(q.site c : ℝ) - x| ≤ h ∧
      (p.restrict (pre d.H) c).Apart (q.restrict (pre d.H) c) none

def pairs (h : ℝ) (m : Counts) : Set (ℤ × ℤ) :=
  {ix | ∃ t ∈ Ico (ix.1 : ℝ) ((ix.1 : ℝ)+1), d.encounter m h t ix.2}

def slack (D : ℝ) : ℝ := Real.log (2 + (d.H : ℝ)) ^ D

def count (D : ℝ) (m : Counts) : ℝ :=
  (Measure.count (d.pairs (d.slack D) m)).toReal

/-- Include the entire unit interval containing the cutoff. -/
def early (D ε : ℝ) (m : Counts) : Prop :=
  ∃ ix ∈ d.pairs (d.slack D) m, (ix.1 : ℝ) ≤ d.n ^ (1-ε)

end Data

/-- The same set of pairs is used for all membership queries. At
equal D, a physical slack h gives book slack h/4 and distance h. -/
def Readers : Prop :=
  (∀ (d : Data) (h : ℝ), ∃ E : Set ((ℤ × ℤ) × Counts), MeasurableSet E ∧
    ∀ m, good m → (d.pairs h m).Finite ∧ ∀ ix, (ix,m) ∈ E ↔ ix ∈ d.pairs h m) ∧
  ∀ (d : Data) (D : ℝ), 1 ≤ D → ∀ m, good m → ∀ i x,
    Bar.countedAt m d.H d.H (uprightOffers d.list) D i x → (i,x) ∈ d.pairs (d.slack D) m

/-- Choose the measurable versions before the realizations. The tail
covers the actual maxima and the port's sum on the same clocks. -/
def SizeTails (S : Scales) : Prop :=
  ∀ C₀ c₀ : ℝ, 2 ≤ C₀ → 0 < c₀ →
    ∃ C c n₀ : ℝ, 0 < C ∧ 0 < c ∧ 1 ≤ n₀ ∧
    ∀ d : Data, n₀ ≤ d.n → d.Allowed S C₀ c₀ →
      ∃ K J : Counts → ℝ, Measurable K ∧ Measurable J ∧
        (∀ m, good m → d.Sizes m (K m) (J m)) ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (N : Ω → Counts), Clocks P N → ∀ y : ℝ, 0 ≤ y →
          P.real {ω | C*d.H + y < max (K (N ω) + J (N ω)) (d.portSize (N ω))} ≤
            C * Real.exp (-c*y)

/-- The crude norm bound precedes the choice of D. -/
def Crude (S : Scales) : Prop :=
  ∀ C₀ c₀ p : ℝ, 2 ≤ C₀ → 0 < c₀ → 1 ≤ p →
    ∃ C n₀ : ℝ, 0 < C ∧ 1 ≤ n₀ ∧
    ∀ d : Data, n₀ ≤ d.n → d.Allowed S C₀ c₀ → ∀ D : ℝ, 1 ≤ D →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N →
      MemLp (d.count D ∘ N) (ENNReal.ofReal p) P ∧
        lpNorm (d.count D ∘ N) (ENNReal.ofReal p) P ≤ C * (d.H : ℝ)^2

def Early (S : Scales) : Prop :=
  ∀ C₀ c₀ D ε J : ℝ, 2 ≤ C₀ → 0 < c₀ → 1 ≤ D → 0 < ε → 0 < J →
    ∃ C n₀ : ℝ, 0 < C ∧ 1 ≤ n₀ ∧
    ∀ d : Data, n₀ ≤ d.n → d.Allowed S C₀ c₀ → d.a ≤ eta S * ε / 2 →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N →
      NullMeasurableSet {ω | d.early D ε (N ω)} P ∧
        P.real {ω | d.early D ε (N ω)} ≤ C * d.n ^ (-J)

/-- The two corresponding inputs of Exchange.times on the very same
normalized family. The exponent a is fixed here and varies in Early. -/
def FamilyEarly (S : Scales) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N → ∀ (ζ a : ℝ) (G : Set Ω),
    ζ ∈ Ioo (0 : ℝ) (1/2) → a ∈ Icc (0 : ℝ) (eta S / 4) →
    Exchange.GoodSet P N (fun _ _ => true) ζ G →
    let F := uprightFamily N S.B ζ a G
    F.SizeTails P ∧ F.EarlyCount P (eta S)

end TetrominoDeposition.Sh.Upright.Cuts

namespace TetrominoDeposition.Sh

open Shells.Variables Upright.Cuts

/-- The sharp small-power bound on the count is a separate part of B2. -/
structure UprightEarly.{u} : Prop where
  pairs : UprightPaths.{u} → Upright.Cuts.Readers
  sizes : UprightPaths.{u} → ∀ (S : Scales) (g : ℝ → ℝ), S.Physical g →
    SizeTails.{u} S ∧ Crude.{u} S
  early : UprightPaths.{u} → ∀ (S : Scales) (g : ℝ → ℝ), S.Physical g →
    Upright.Intervals.{u} S (g 0) → Early.{u} S ∧ FamilyEarly.{u} S

end TetrominoDeposition.Sh
