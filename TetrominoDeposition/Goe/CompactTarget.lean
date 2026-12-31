/-
Le Chen. T:goe-flat, statements only: the first two assertions of L:goe-compact on one compact set,
at a fixed positive fraction. The interpolated rewards are tight, and the actual rewards are
uniformly close to them in probability. Book, Chapter 18 (E:goe-compact-1, E:goe-box-bound,
E:goe-compact-4).
-/
module

public import TetrominoDeposition.Mix.OrderTarget
public import TetrominoDeposition.Shells.OrdinarySupplyTarget
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.CompactOpen

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Goe

open Cell (AxisZ)
open Shells (History Endpoints before)

universe u

/-! ### The rewards at real cuts -/

/-- The rewards of the paths from the input i to the output j over the forward interval (s,t].
A path is stored in backward order, and forward time r is the age -r. The first layer includes
a ring at t, and the last layer excludes a ring at s. -/
def cutRewards (X : AxisZ) (s t : ℝ) (i j : ℤ) : Set ℝ :=
  (fun p : History => (p.reward : ℝ)) '' {p | Endpoints X none (before (-t)) (before (-s)) j i p}

/-- K^lat_{s,t}(i,j), with the value zero for a missing reward. In particular it is zero for
t < s, and for t = s. -/
def cutReward (X : AxisZ) (s t : ℝ) (i j : ℤ) : ℝ := sSup (cutRewards X s t i j)

/-- F_n(s,x;t,y) at the sites x = i/n^(2/3) and y = j/n^(2/3), for the flat speed c. -/
def rescaledReward (X : AxisZ) (c n s t : ℝ) (i j : ℤ) : ℝ :=
  (cutReward X (n * s) (n * t) i j - c * n * (t - s)) / n ^ (1 / 3 : ℝ)

/-! ### The interpolation -/

/-- The interpolation of U from the integer points, linear in each of the four coordinates. -/
def fourLinear (U : (Fin 4 → ℤ) → ℝ) (p : Fin 4 → ℝ) : ℝ :=
  ∑ e : Fin 4 → Bool, (∏ a, if e a then Int.fract (p a) else 1 - Int.fract (p a)) *
    U fun a => ⌊p a⌋ + if e a then 1 else 0

/-- I_n at z = (s,x,t,y): interpolate the rewards at integer times and sites, evaluate at
(ns, n^(2/3) x, nt, n^(2/3) y), then centre and divide. -/
def rescaledField (X : AxisZ) (c n : ℝ) (z : Fin 4 → ℝ) : ℝ :=
  (fourLinear (fun k => cutReward X (k 0) (k 2) (k 1) (k 3))
    ![n * z 0, n ^ (2 / 3 : ℝ) * z 1, n * z 2, n ^ (2 / 3 : ℝ) * z 3] -
      c * n * (z 2 - z 0)) / n ^ (1 / 3 : ℝ)

/-! ### One compact set -/

/-- The box of the book: |s|, |x|, |t|, |y| ≤ M and t - s ≥ η. -/
def spaceTimeBox (M η : ℝ) : Set (Fin 4 → ℝ) := {z | (∀ a, |z a| ≤ M) ∧ η ≤ z 2 - z 0}

/-- The point (s,x,t,y) at the real cuts s, t and the sites i, j. -/
def latticePoint (n s t : ℝ) (i j : ℤ) : Fin 4 → ℝ :=
  ![s, i / n ^ (2 / 3 : ℝ), t, j / n ^ (2 / 3 : ℝ)]

/-- E:goe-box-bound: every reward in the box is attained, and |F_n| ≤ A there. -/
def BoxBounded (X : AxisZ) (c n M η A : ℝ) : Prop :=
  ∀ (s t : ℝ) (i j : ℤ), latticePoint n s t i j ∈ spaceTimeBox M η →
    IsGreatest (cutRewards X (n * s) (n * t) i j) (cutReward X (n * s) (n * t) i j) ∧
      |rescaledReward X c n s t i j| ≤ A

/-- E:goe-compact-4: F_n changes by at most A between two points of the box whose times differ
by at most δ and whose sites differ by at most δ^(2/3). -/
def BoxModulus (X : AxisZ) (c n M η δ A : ℝ) : Prop :=
  ∀ (s t s' t' : ℝ) (i j i' j' : ℤ), latticePoint n s t i j ∈ spaceTimeBox M η →
    latticePoint n s' t' i' j' ∈ spaceTimeBox M η → |s - s'| ≤ δ → |t - t'| ≤ δ →
    |(i : ℝ) - i'| ≤ δ ^ (2 / 3 : ℝ) * n ^ (2 / 3 : ℝ) →
    |(j : ℝ) - j'| ≤ δ ^ (2 / 3 : ℝ) * n ^ (2 / 3 : ℝ) →
      |rescaledReward X c n s t i j - rescaledReward X c n s' t' i' j'| ≤ A

/-- In the box some reward is missing, or some F_n is farther than ε from I_n. -/
def FarFromField (X : AxisZ) (c n M η ε : ℝ) : Prop :=
  ∃ (s t : ℝ) (i j : ℤ), latticePoint n s t i j ∈ spaceTimeBox M η ∧
    (¬ IsGreatest (cutRewards X (n * s) (n * t) i j) (cutReward X (n * s) (n * t) i j) ∨
      ε < |rescaledReward X c n s t i j - rescaledField X c n (latticePoint n s t i j)|)

/-! ### The assertions on one marked clock space -/

variable {Ω : Type u} [MeasurableSpace Ω]

/-- The marked clocks on the whole time line, from two independent samples of the half line. -/
def wholeAxis (N : Ω → ℤ → ℝ≥0 → ℕ) (B : Ω → ℤ × ℕ → Bool) : Ω × Ω → AxisZ :=
  Prod.map (Cell.stored N B) (Cell.stored N B)

/-- The quantitative form, on every box. The constants depend on the box, and the threshold
for n also on u and δ. -/
def BoxControl (P : Measure Ω) (N : Ω → ℤ → ℝ≥0 → ℕ) (B : Ω → ℤ × ℕ → Bool) (c : ℝ) : Prop :=
  ∀ M η : ℝ, 1 ≤ M → 0 < η → η ≤ 1 → ∃ (C : ℝ) (k : ℕ), 1 ≤ C ∧
    ∀ u : ℝ, 1 ≤ u → ∀ δ : ℝ, 0 < δ → δ < η / 12 → ∀ᶠ n : ℝ in atTop,
      (P.prod P).real {ω | ¬ (BoxBounded (wholeAxis N B ω) c n M η (C * (1 + u) ^ k) ∧
        BoxModulus (wholeAxis N B ω) c n M η δ
          (C * δ ^ (1 / 3 : ℝ) * (u + Real.log (2 + 1 / δ)) ^ k))} ≤ C * Real.exp (-u)

/-- The laws of I_n on the box are tight for uniform convergence, along every sequence n → ∞
of positive reals. The variables are measurable up to null sets, so these are their laws. -/
def FieldTight (P : Measure Ω) (N : Ω → ℤ → ℝ≥0 → ℕ) (B : Ω → ℤ × ℕ → Bool) (c M η : ℝ) :
    Prop :=
  letI : MeasurableSpace C(spaceTimeBox M η, ℝ) := borel _
  ∀ n : ℕ → ℝ, (∀ m, 0 < n m) → Tendsto n atTop atTop →
    ∃ I : ℕ → Ω × Ω → C(spaceTimeBox M η, ℝ),
      (∀ m ω z, I m ω z = rescaledField (wholeAxis N B ω) c (n m) z) ∧
      (∀ m, AEMeasurable (I m) (P.prod P)) ∧
      IsTightMeasureSet (range fun m => (P.prod P).map (I m))

/-- E:goe-compact-1 on the box. A missing reward counts as an infinite error. -/
def FieldClose (P : Measure Ω) (N : Ω → ℤ → ℝ≥0 → ℕ) (B : Ω → ℤ × ℕ → Bool) (c M η : ℝ) :
    Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n : ℝ => (P.prod P) {ω | FarFromField (wholeAxis N B ω) c n M η ε}) atTop (𝓝 0)

/-- What the model has to supply, at one scale S: the cost comparison P:tt-cost, the intervals
of ordinary paths L:tt-ordinary, and b(t)³ ≍ t. -/
def SlabInputs (P : Measure Ω) (N : Ω → ℤ → ℝ≥0 → ℕ) (B : Ω → ℤ × ℕ → Bool) (v : ℝ → ℝ) :
    Prop :=
  ∃ S : Shells.Variables.Scales, S.Physical v ∧
    Shells.Interior.Costs (P.prod P) (wholeAxis N B) S v ∧
    Shells.Intervals (P.prod P) (wholeAxis N B) S (v 0) ∧
    ∃ l L : ℝ, 0 < l ∧ ∀ᶠ t : ℝ in atTop, l * t ≤ S.B t ^ 3 ∧ S.B t ^ 3 ≤ L * t

/-! ### The targets -/

/-- **Tightness on one compact set.** The first two assertions of L:goe-compact on the box
with parameters M and η, at every positive fraction, for the flat speed v(0) of the book. -/
def CompactTarget : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → ∀ v : ℝ → ℝ, Mix.PhysicalSpeed.{u} α v →
    ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
      (N : S → ℤ → ℝ≥0 → ℕ) (B : S → ℤ × ℕ → Bool), MarkedClocks α P N B →
    ∀ M η : ℝ, 1 ≤ M → 0 < η → η ≤ 1 →
      FieldTight P N B (v 0) M η ∧ FieldClose P N B (v 0) M η

/-- Step 1. The inputs hold on every marked clock space, by theorems of the library. -/
def SlabInputsSupply : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → ∀ v : ℝ → ℝ, Mix.PhysicalSpeed.{u} α v →
    ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
      (N : S → ℤ → ℝ≥0 → ℕ) (B : S → ℤ × ℕ → Bool), MarkedClocks α P N B → SlabInputs P N B v

/-- Step 2. The bound and the modulus at actual cuts: replace the ends of an optimal path. -/
def BoxControlSupply : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → ∀ v : ℝ → ℝ,
    ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
      (N : S → ℤ → ℝ≥0 → ℕ) (B : S → ℤ × ℕ → Bool), MarkedClocks α P N B →
    SlabInputs P N B v → BoxControl P N B (v 0)

/-- Step 3. Interpolation, measurability and compactness. No estimate of the model is used. -/
def InterpolationSupply : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → ∀ c : ℝ,
    ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
      (N : S → ℤ → ℝ≥0 → ℕ) (B : S → ℤ × ℕ → Bool), MarkedClocks α P N B →
    BoxControl P N B c → ∀ M η : ℝ, 1 ≤ M → 0 < η → η ≤ 1 →
      FieldTight P N B c M η ∧ FieldClose P N B c M η

end TetrominoDeposition.Goe
