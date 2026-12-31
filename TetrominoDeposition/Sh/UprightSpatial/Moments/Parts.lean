/-
Le Chen. I8b. Book, Chapter 20. Adapted from SQ1 Q9, Sh/Spatial/PartsTarget.lean.
-/
module

public import TetrominoDeposition.Sh.UprightPriceSumTarget
public import TetrominoDeposition.Sh.UprightSpatial.Positions.Sites
public import TetrominoDeposition.Sh.UprightLower.CostGeometric
public import TetrominoDeposition.Sh.UprightLower.LocalTests
public import TetrominoDeposition.Sh.UprightGrowth.Meeting.Selection

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.UprightSpatial.Moments

open Graphical Upright

universe u

structure Inputs : Prop where
  layer : AnchorLayer.{u}
  growth : UprightGrowth.{u}
  tests : BarTests.{u}
  contacts : UprightContactMoments.{u}
  lower : UprightLower.{u}

lemma tie_separated {n : ℕ} (hn : 1 ≤ n) (a : ℤ) :
    IntegerContacts.Separated [(0,0)] [(n,(a:ℝ)/4)] := by
  simp [IntegerContacts.Separated,show 0 < n by omega]

/-- I8a at all cuts, with the count. -/
def CountBound : Prop :=
  ∃ (lam : ℝ) (G : ℝ → ℝ), 0 < lam ∧ lam < 1 ∧ (∀ q, 1 ≤ q → 0 < G q) ∧
    Positions.CountMoments.{u} lam G

/-! The prefix runs from t to s in backward time. The two lists
are singletons, the right one carrying price a/4 throughout the prefix. -/

abbrev Pair := WithBot ℝ × WithBot ℝ

def arrival (x : Counts) (t s : Time) (n : ℕ) (a : ℤ) : ℤ → Pair :=
  IntegerContacts.priced x t s [(0,0)] [(n,(a:ℝ)/4)] 0

def joint (v : Pair) : WithBot ℝ := max v.1 v.2

abbrev left (v : Pair) : Prop := v.1 ≠ ⊥ ∧ v.2 ≤ v.1

def cut (p : ℤ → Pair) : ℤ := sSup {i | left (p i)}

def total (x : Counts) (t s : Time) (n : ℕ) (a i : ℤ) : WithBot ℝ :=
  joint (arrival x t s n a i) + (BarTest.free x s i : WithBot ℝ)

def optimum (x : Counts) (t : Time) (n : ℕ) (a : ℤ) : ℝ :=
  max (BarTest.free x t 0) ((a:ℝ)/4 + BarTest.free x t n)

def contact (x : Counts) (t s : Time) (n : ℕ) (a : ℤ) (h : ℝ) : Prop :=
  IntegerContacts.Contact x t s [(0,0)] [(n,(a:ℝ)/4)] 0 h

def near (x : Counts) (t s : Time) (n : ℕ) (a : ℤ) (h : ℝ) : ℕ :=
  {i | ((optimum x t n a - h : ℝ) : WithBot ℝ) ≤ total x t s n a i}.ncard

variable {Ω : Type*} [MeasurableSpace Ω]

def weight (p : ℕ) (a : ℤ) : ℝ≥0∞ := ENNReal.ofReal ((1 + |(a:ℝ)/4|)^p)

def scale (P : Measure Ω) (N : Ω → Counts) (t : Time) (n p : ℕ) : ℝ :=
  (∫ ω, (1 + |Ties.diff N t n ω|)^(p+2) ∂P) ^ ((p:ℝ)/(p+2))

/-- J and J* at the quarter prices, D. -/
def duration (P : Measure Ω) (N : Ω → Counts) (t : Time) (n p : ℕ) (h : ℝ) : ℝ≥0∞ :=
  ∑' a : ℤ, weight p a * ∫⁻ s in Ioc (0:ℝ) t,
    P {ω | contact (N ω) t s.toNNReal n a h}

def positions (P : Measure Ω) (N : Ω → Counts) (t : Time) (n p : ℕ) (h : ℝ) : ℝ≥0∞ :=
  ∑' a : ℤ, weight p a * ∫⁻ s in Ioc (0:ℝ) t, ∫⁻ ω,
    {z | contact (N z) t s.toNNReal n a h}.indicator
      (fun z => (near (N z) t s.toNNReal n a h : ℝ≥0∞)) ω ∂P

def Paired : Prop :=
  ∀ p : ℕ, ∃ lam C : ℝ, 0 < lam ∧ lam < 1 ∧ 0 < C ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ t : Time, 2 ≤ t → ∀ n : ℕ, 1 ≤ n →
        ∀ h : ℝ, 1 ≤ h → duration P N t n p h ≤ positions P N t n p h ∧
          positions P N t n p h ≤ ENNReal.ofReal
            (C * scale P N t n p * Real.exp (C * h ^ (1-lam)))

/-- I7 is in cell units. Convert its single boundary gain back to book units. -/
def gainAt (x : Counts) (t s : Time) (n : ℕ) (a : ℤ) : ℝ :=
  let p := arrival x t s n a
  let k := cut p
  if left (p k) ∧ (p (k+1)).1 < (p (k+1)).2 then
    Bar.tieGain x s t ⟨1, Nat.one_pos, fun _ => 0, fun _ => 0, n⟩ a k / 4
  else 0

/-- I7 keeps the singleton fixed and shifts the list to the left.
Thus the two bonds at the cut start at k−1 and k. -/
def roughness (p : ℤ → Pair) (f : ℤ → ℝ) (i : ℤ) : ℝ :=
  let k := cut p
  let d := fun j => |f (j+1) - f j|
  1 + max (max (d (i-1)) (d i)) (max (d (k-1)) (d k))

def Vacancy : Prop :=
  (∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N → ∀ t : Time, 2 ≤ t → ∀ n : ℕ, 1 ≤ n → ∀ a : ℤ,
      ENNReal.ofReal (Ties.gain P N t n a) =
        ∫⁻ s in Ioc (0:ℝ) t, ∫⁻ ω, ENNReal.ofReal
          (gainAt (N ω) t s.toNNReal n a) ∂P) ∧
  ∀ (x : Counts), good x → Cell.exactDepth x → ∀ (t s : Time), s ≤ t →
    ∀ n : ℕ, 1 ≤ n → ∀ a i : ℤ, total x t s n a i = ↑(optimum x t n a) →
      let p := arrival x t s n a
      let f := BarTest.free x s
      let Y := roughness p f i
      gainAt x t s n a ≤ 6 * Y ∧ (0 < gainAt x t s n a → contact x t s n a (4*Y))

/-- The weighted sum of I7 gains. I6 supplies the sign. The bound includes p = 0. -/
def Weighted : Prop :=
  ∃ C : ℕ → ℝ, ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N → ∀ t : Time, 2 ≤ t → ∀ n : ℕ, 1 ≤ n → ∀ p : ℕ,
      let g := fun a : ℤ => (1 + |(a:ℝ)/4|)^p * Ties.gain P N t n a
      Summable g ∧ ∑' a, g a ≤ C p *
        (∫ ω, (1 + |Ties.diff N t n ω|)^(p+2) ∂P) ^ ((p:ℝ)/(p+2))

def PairFromCount : Prop := Inputs.{u} → CountBound.{u} → Paired.{u}
def GainsFromPair : Prop := Inputs.{u} → Paired.{u} → Vacancy.{u} → Weighted.{u}

end TetrominoDeposition.Sh.UprightSpatial.Moments
