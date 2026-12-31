/-
Le Chen. T:sh-order. The probability layer for anchor scores with a move reward. Book,
Chapter 20. Statement only. The clocks have rate one, every decision is allowed, and the
reward of a move is any number in (0,1].
-/
module

public import TetrominoDeposition.Sh.PathTarget
public import TetrominoDeposition.Cell.RestartTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh

open Graphical Cell

universe u

/-! ### The random field -/

/-- The physical duration of a window. -/
def span (w : Window) : Time := w.val.2 - w.val.1

/-- The best value of a pair of sites. Values are nonnegative, so -1 stands for no path. -/
def pairValue (ρ : ℝ) (n : Counts) (w : Window) (x y : ℤ) : ℝ :=
  (best ρ n full w.val.1 w.val.2 x y).unbotD (-1)

/-- At an output z and a window: the values by the offset of the input. At a fixed site z and a
window: the scores of both ends at all tilts. -/
abbrev AnchorField := ℤ → Window → (ℤ → ℝ) × (EndFixed → ℝ → ℝ)

def anchorField (ρ : ℝ) (n : Counts) : AnchorField := fun z w =>
  (fun i => pairValue ρ n w (z + i) z, fun side u => score ρ n full z w side u)

/-- Reflection about site zero changes the sign of offsets and tilts. -/
def reflectField (X : AnchorField) : AnchorField := fun z w =>
  (fun i => (X (-z) w).1 (-i), fun side u => (X (-z) w).2 side (-u))

/-- The mean score from time zero. -/
def fieldMean {S : Type*} [MeasurableSpace S] (ρ : ℝ) (P : Measure S) (N : S → Counts)
    (side : EndFixed) (z : ℤ) (t : Time) (u : ℝ) : ℝ :=
  ∫ ω, score ρ (N ω) full z (initialWindow t) side u ∂P

/-! ### Depth and reach -/

/-- A search with at most three senders at each decision. -/
def anchorSearch (side : EndFixed) (n : Counts) (w : Window) (z : ℤ) : ℕ → Prop :=
  seek side n {0} {-1, 0, 1} w.val.1 w.val.2 z

/-- The offsets of the opposite ends of all paths from the fixed site. -/
def anchorReach (ρ : ℝ) (side : EndFixed) (n : Counts) (w : Window) (z : ℤ) : Set ℤ :=
  {i | best ρ n full w.val.1 w.val.2 (side.start z i) (side.finish z i) ≠ ⊥}

def reachRight (ρ : ℝ) (side : EndFixed) (n : Counts) (w : Window) (z : ℤ) : ℕ :=
  (sSup (anchorReach ρ side n w z)).toNat

def reachLeft (ρ : ℝ) (side : EndFixed) (n : Counts) (w : Window) (z : ℤ) : ℕ :=
  (-sInf (anchorReach ρ side n w z)).toNat

/-- One reader gives all values and scores on one almost sure event. It is measurable in the
window and the counts together, so a cut can be a random real time. -/
def AnchorReader.{v} : Prop :=
  (∀ ρ ∈ Ioc (0 : ℝ) 1, ∃ read : Window × Counts → ℤ → (ℤ → ℝ) × (EndFixed → ℝ → ℝ),
    Measurable read ∧ ∀ n, good n → exactDepth n → ∀ w z, read (w, n) z = anchorField ρ n z w) ∧
  ∀ (S : Type v) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (N : S → Counts), Clocks P N → ∀ᵐ ω ∂P, good (N ω) ∧ exactDepth (N ω)

/-- A path with k decisions gives a search of depth k from either end. Depth k in duration R has
probability at most (3R)^k/k!, from either end. -/
def AnchorDepth.{v} : Prop :=
  (∀ ρ n (w : Window) y cs x r, moves ρ n full w.val.1 y (Ioc w.val.1 w.val.2) cs x r →
    ∀ side : EndFixed, anchorSearch side n w (side.pin x y) cs.length) ∧
  ∀ (S : Type v) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (N : S → Counts), Clocks P N → ∀ side w z,
      DepthLaw P (fun ω => anchorSearch side (N ω) w z) (3 * (span w : ℝ))

/-- From either end the reached sites form an interval around the fixed site. Each outward reach
is Poisson with mean the duration. The two reaches need not be independent. -/
def AnchorReaches.{v} : Prop :=
  ∀ ρ ∈ Ioc (0 : ℝ) 1,
    (∀ n, good n → exactDepth n → ∀ side w z, anchorReach ρ side n w z =
      Icc (-(reachLeft ρ side n w z : ℤ)) (reachRight ρ side n w z)) ∧
    ∀ (S : Type v) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
      (N : S → Counts), Clocks P N → ∀ side w z,
        HasLaw (fun ω => reachRight ρ side (N ω) w z) (poissonMeasure (span w)) P ∧
        HasLaw (fun ω => reachLeft ρ side (N ω) w z) (poissonMeasure (span w)) P

/-- All moments. The constant depends on the exponent and on a bound for the duration, and not
on the reward, the tilt, the sites or the clock space. -/
def AnchorMoments.{v} : Prop :=
  (∀ p : ℝ≥0, ∀ R : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ ρ ∈ Ioc (0 : ℝ) 1,
    ∀ (S : Type v) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
      (N : S → Counts), Clocks P N → ∀ w : Window, (span w : ℝ) ≤ R →
      (∀ z side u, MemLp (fun ω => score ρ (N ω) full z w side u) p P ∧
        eLpNorm (fun ω => score ρ (N ω) full z w side u) p P ≤
          ENNReal.ofReal (C * (1 + |u|))) ∧
      ∀ x y, MemLp (fun ω => pairValue ρ (N ω) w x y) p P ∧
        eLpNorm (fun ω => pairValue ρ (N ω) w x y) p P ≤ ENNReal.ofReal C) ∧
  ∀ ρ ∈ Ioc (0 : ℝ) 1,
    ∀ (S : Type v) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
      (N : S → Counts), Clocks P N → ∀ w z side u, ∀ θ : ℝ, 0 ≤ θ →
      Integrable (fun ω => Real.exp (θ * score ρ (N ω) full z w side u)) P ∧
      ∫ ω, Real.exp (θ * score ρ (N ω) full z w side u) ∂P ≤
        Real.exp (Real.exp (θ * (1 + |u|)) * (3 * (span w : ℝ)))

/-! ### Laws -/

/-- The whole field keeps its law under shifts of space and time and under reflection. One pair
of sites can be exchanged. The two ends do not have one law: with positive reward the score
from an output is zero if that site does not ring, and from an input if three sites do not. -/
def AnchorLaws.{v} : Prop :=
  ∀ ρ ∈ Ioc (0 : ℝ) 1,
    ∀ (S : Type v) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
      (N : S → Counts), Clocks P N →
      let X := fun ω => anchorField ρ (N ω)
      (∀ d : ℤ, IdentDistrib (fun ω => shift d (X ω)) X P P) ∧
      (∀ a : Time, IdentDistrib (fun ω z w => X ω z (moveWindow a w)) X P P) ∧
      IdentDistrib (fun ω => reflectField (X ω)) X P P ∧
      ∀ w x y, IdentDistrib (fun ω => pairValue ρ (N ω) w x y)
        (fun ω => pairValue ρ (N ω) w y x) P P

/-- The counts after the time a, up to the time e. -/
def slabCounts (a e : Time) (n : Counts) : Counts := fun i t => n i (min (a + t) e) - n i a

/-- A fixed cut belongs to the past. The past and the future are independent, with their clocks,
and the future has the original law. The same holds for any sequence of slabs in order. -/
def AnchorRestart.{v} : Prop :=
  ∀ ρ ∈ Ioc (0 : ℝ) 1,
    ∀ (S : Type v) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
      (N : S → Counts), Clocks P N →
      let X := fun ω => anchorField ρ (N ω)
      (∀ a : Time,
        let past := fun ω => ((fun i t => N ω i (min t a) : Counts),
          fun (z : ℤ) (w : {w : Window // w.val.2 ≤ a}) => X ω z w.val)
        let future := fun ω => ((fun i t => N ω i (a + t) - N ω i a : Counts),
          (fun z w => X ω z (moveWindow a w) : AnchorField))
        IndepFun past future P ∧ IdentDistrib future (fun ω => (N ω, X ω)) P P) ∧
      ∀ a : ℕ → Time, Monotone a → iIndepFun (fun k ω => (slabCounts (a k) (a (k + 1)) (N ω),
        fun (z : ℤ) (w : {w : Window // a k ≤ w.val.1 ∧ w.val.2 ≤ a (k + 1)}) =>
          X ω z w.val)) P

/-! ### Means and speed -/

/-- g is the speed at reward ρ on every clock space, from either end and every site. It is the
least upper bound of the mean score per unit time, and its limit. -/
def AnchorSpeedOn.{v} (ρ : ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ (S : Type v) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (N : S → Counts), Clocks P N → ∀ (side : EndFixed) (z : ℤ) (u : ℝ),
      IsLUB ((fun t : Time => fieldMean ρ P N side z t u / t) '' Ioi 0) (g u) ∧
      Tendsto (fun t : Time => fieldMean ρ P N side z t u / t) atTop (𝓝 (g u))

/-- The mean score is superadditive in time, and convex, even and t-Lipschitz in the tilt. -/
def AnchorMeans.{v} : Prop :=
  ∀ ρ ∈ Ioc (0 : ℝ) 1,
    ∀ (S : Type v) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
      (N : S → Counts), Clocks P N → ∀ (side : EndFixed) (z : ℤ),
      let m := fieldMean ρ P N side z
      (∀ s t u, m s u + m t u ≤ m (s + t) u) ∧
      ∀ t, ConvexOn ℝ univ (m t) ∧ (∀ u, m t (-u) = m t u) ∧
        ∀ u v, |m t u - m t v| ≤ t * |u - v|

/-- The speed exists. A path that follows the extreme site gives the lower bound ρ + |u|, and a
path that stays gives one. -/
def AnchorLimit.{v} : Prop :=
  ∀ ρ ∈ Ioc (0 : ℝ) 1, ∃ g : ℝ → ℝ, AnchorSpeedOn.{v} ρ g ∧ ConvexOn ℝ univ g ∧
    (∀ u, g (-u) = g u) ∧ (∀ u v, |g u - g v| ≤ |u - v|) ∧
    ∀ u, max 1 (ρ + |u|) ≤ g u ∧ g u ≤ 3 * Real.exp 1 * (1 + |u|)

/-- **Q0.** -/
def AnchorLayer : Prop :=
  AnchorReader.{u} ∧ AnchorDepth.{u} ∧ AnchorReaches.{u} ∧ AnchorMoments.{u} ∧
    AnchorLaws.{u} ∧ AnchorRestart.{u} ∧ AnchorMeans.{u} ∧ AnchorLimit.{u}

end TetrominoDeposition.Sh
