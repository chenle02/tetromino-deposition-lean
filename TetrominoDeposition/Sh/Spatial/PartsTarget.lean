/-
Le Chen. Remaining inputs to the proof. Book, Chapter 20. Statements only.
-/
module

public import TetrominoDeposition.Sh.AnchorSpatialMomentsTarget
public import TetrominoDeposition.Sh.AnchorTarget
public import TetrominoDeposition.Sh.AnchorContactsTarget
public import TetrominoDeposition.Sh.AnchorLowerTarget

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.AnchorMoment

open Graphical

universe u

/-- Earlier project statements, with Q6 supplying all tests. -/
structure Inputs : Prop where
  words : PathLayer.{u}
  paths : AnchorPaths
  layer : AnchorLayer.{u}
  growth : AnchorGrowth.{u}
  strict : AnchorStrict.{u}
  tests : AnchorTests.{u}
  contacts : AnchorContacts.{u}
  lower : AnchorLower.{u}

/-- E:sh-variance-2 at all cuts, with the exact count. -/
def CountBound : Prop :=
  ∃ (lam : ℝ) (G : ℝ → ℝ), 0 < lam ∧ lam < 1 ∧ (∀ q, 1 ≤ q → 0 < G q) ∧
    AnchorCountMoments.{u} lam G

/-! The prefix runs from t to s in backward time. The two lists
are singletons, the right one carrying price a throughout the prefix. -/

abbrev Pair := WithBot ℝ × WithBot ℝ

def arrival (x : Counts) (t s : Time) (n : ℕ) (a : ℤ) : ℤ → Pair :=
  Contacts.priced x t s [(0,0)] [(n,0)] a

def joint (v : Pair) : WithBot ℝ := max v.1 v.2

abbrev left (v : Pair) : Prop := v.1 ≠ ⊥ ∧ v.2 ≤ v.1

def cut (p : ℤ → Pair) : ℤ := sSup {i | left (p i)}

def total (x : Counts) (t s : Time) (n : ℕ) (a i : ℤ) : WithBot ℝ :=
  joint (arrival x t s n a i) + (AnchorTest.free x s i : WithBot ℝ)

def optimum (x : Counts) (t : Time) (n : ℕ) (a : ℤ) : ℝ :=
  max (AnchorTest.free x t 0) (a + AnchorTest.free x t n)

def contact (x : Counts) (t s : Time) (n : ℕ) (a : ℤ) (h : ℝ) : Prop :=
  Contacts.Contact x t s [(0,0)] [(n,0)] a h

def near (x : Counts) (t s : Time) (n : ℕ) (a : ℤ) (h : ℝ) : ℕ :=
  {i | ((optimum x t n a - h : ℝ) : WithBot ℝ) ≤ total x t s n a i}.ncard

variable {Ω : Type*} [MeasurableSpace Ω]

def weight (p : ℕ) (a : ℤ) : ℝ≥0∞ := ENNReal.ofReal ((1 + |(a:ℝ)|)^p)

def scale (P : Measure Ω) (N : Ω → Counts) (t : Time) (n p : ℕ) : ℝ :=
  (∫ ω, (1 + |anchorDiff N t n ω|)^(p+2) ∂P) ^ ((p:ℝ)/(p+2))

/-- J and J* in physical cut time, D. -/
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

/-! E:sh-variance-7. A sender at z pays one on the stay and both moves.
Insert after updating by shifting the right colour only. -/

def update (p : ℤ → Pair) (z j : ℤ) : Pair :=
  if |j-z| ≤ 1 then
    (max (p j).1 ((p z).1 + (1 : WithBot ℝ)), max (p j).2 ((p z).2 + (1 : WithBot ℝ)))
  else p j

def imageSite (p : ℤ → Pair) (j : ℤ) : ℤ := if (p j).2 ≤ (p j).1 then j else j+1

def inserted (p : ℤ → Pair) (f : ℤ → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ j : ℤ, joint (p j) + (f (imageSite p j) : WithBot ℝ) = ↑v}

/-- Sum of the two nonnegative contributions at the opposite boundary.
The equalities in the two comparisons both favour the left source. -/
def gainAt (p : ℤ → Pair) (f : ℤ → ℝ) : ℝ :=
  let k := cut p
  if left (p k) ∧ (p (k+1)).1 < (p (k+1)).2 then
    let u := (joint (p k)).unbotD 0
    let v := (joint (p (k+1))).unbotD 0
    let g := if v ≤ u+1 then k+2 else k+1
    let g' := if u < v+1 then k else k+1
    max (min (u+1) v + f g - inserted (update p k) f) 0 +
    max (min u (v+1) + f g' - inserted (update p (k+1)) f) 0
  else 0

def roughness (p : ℤ → Pair) (f : ℤ → ℝ) (i : ℤ) : ℝ :=
  let k := cut p
  let d := fun j => |f (j+1) - f j|
  1 + max (max (d (i-1)) (d i)) (max (d k) (d (k+1)))

def Vacancy : Prop :=
  (∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N → ∀ t : Time, 2 ≤ t → ∀ n : ℕ, 1 ≤ n → ∀ a : ℤ,
      ENNReal.ofReal (anchorPriceGain P N t n a) =
        ∫⁻ s in Ioc (0:ℝ) t, ∫⁻ ω, ENNReal.ofReal
          (gainAt (arrival (N ω) t s.toNNReal n a) (AnchorTest.free (N ω) s.toNNReal)) ∂P) ∧
  ∀ (x : Counts), good x → Cell.exactDepth x → ∀ (t s : Time), s ≤ t →
    ∀ n : ℕ, 1 ≤ n → ∀ a i : ℤ, total x t s n a i = ↑(optimum x t n a) →
      let p := arrival x t s n a
      let f := AnchorTest.free x s
      let Y := roughness p f i
      gainAt p f ≤ 6 * Y ∧ (0 < gainAt p f → contact x t s n a (4*Y))

/-- E:sh-variance-8. The sign is in Q8. The bound includes p = 0. -/
def Weighted : Prop :=
  ∃ C : ℕ → ℝ, ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N → ∀ t : Time, 2 ≤ t → ∀ n : ℕ, 1 ≤ n → ∀ p : ℕ,
      let g := fun a : ℤ => (1 + |(a:ℝ)|)^p * anchorPriceGain P N t n a
      Summable g ∧ ∑' a, g a ≤ C p *
        (∫ ω, (1 + |anchorDiff N t n ω|)^(p+2) ∂P) ^ ((p:ℝ)/(p+2))

/-- Q9a, D. -/
def CountFromTests : Prop := Inputs.{u} → CountBound.{u}

/-- Q9b, D. -/
def PairFromCount : Prop := Inputs.{u} → CountBound.{u} → Paired.{u}

/-- Q9c, D. -/
def VacancyFromPaths : Prop := Inputs.{u} → Vacancy.{u}

/-- Q9d, D. -/
def GainsFromPair : Prop := Inputs.{u} → Paired.{u} → Vacancy.{u} → Weighted.{u}

/-- Q9 assembly, D and W10. -/
def FromParts : Prop :=
  CountFromTests.{u} → PairFromCount.{u} → VacancyFromPaths.{u} →
    GainsFromPair.{u} → Inputs.{u} → AnchorSpatialMoments.{u}

end TetrominoDeposition.Sh.AnchorMoment
