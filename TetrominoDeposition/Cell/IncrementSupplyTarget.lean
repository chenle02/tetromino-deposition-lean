/-
Le Chen. The weighted increments of the excess functions from the gain of an extra entry and
the count of contacts. Book, Chapters 13 and 15.
We compare two starting points by varying the amount added to one score. This idea comes from
Two sources and the fluctuation scale in planar first-passage percolation, a
manuscript of the FPP-fluctuations project, through Section 3 of the Hexagon preprint
Fluctuations and curvature in planar first-passage percolation contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.FlatIncrementsTarget

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TetrominoDeposition.Cell

open Graphical

universe u

namespace IncrementSupply

/-- A finite passage value read as a real number; unreachable is ⊥. -/
def lift (v : WithBot ℤ) : WithBot ℝ := v.map (fun z : ℤ => (z:ℝ))

/-- A_i: the best score from site i at physical time s to the output 0 at time t, i.e. backward
age t − s from the first source (Chapter 13). -/
def left (n : Counts) (b : Marks) (t s : Time) (i : ℤ) : WithBot ℝ :=
  lift (passage n b s t i 0)

/-- B_i: the same from the second source at distance y. -/
def right (n : Counts) (b : Marks) (t s : Time) (y i : ℤ) : WithBot ℝ :=
  lift (passage n b s t i y)

/-- Ψ_i = max(A_i, B_i + a) (Chapter 13). -/
def joint (n : Counts) (b : Marks) (t s : Time) (y a i : ℤ) : WithBot ℝ :=
  max (left n b t s i) (right n b t s y i + ((a:ℝ) : WithBot ℝ))

/-- Left colour (Chapter 13): a finite score attained by the first source, ties included, or a
site at most zero not yet reached. -/
def isLeft (n : Counts) (b : Marks) (t s : Time) (y a i : ℤ) : Prop :=
  (∃ v : ℝ, left n b t s i = v ∧ right n b t s y i + ((a:ℝ) : WithBot ℝ) ≤ v) ∨
    (i ≤ 0 ∧ left n b t s i = ⊥ ∧ right n b t s y i = ⊥)

/-- k: the last left site (Chapter 13). -/
def cut (n : Counts) (b : Marks) (t s : Time) (y a : ℤ) : ℤ :=
  sSup {i | isLeft n b t s y a i}

/-- φ(i): the best remaining score into i over physical (0, s], that is from backward age t − s up
to age t (Chapter 15). -/
def rest (n : Counts) (b : Marks) (s : Time) (i : ℤ) : ℝ :=
  lineScore n b i (initialWindow s) .output 0

/-- Ψ_i + φ(i). -/
def total (n : Counts) (b : Marks) (t s : Time) (y a i : ℤ) : WithBot ℝ :=
  joint n b t s y a i + ((rest n b s i : ℝ) : WithBot ℝ)

/-- M^a = max(H_t(0), a + H_t(y)) (Chapter 15). -/
def best (n : Counts) (b : Marks) (t : Time) (y a : ℤ) : ℝ :=
  max (lineScore n b 0 (initialWindow t) .output 0)
    (a + lineScore n b y (initialWindow t) .output 0)

/-- E_r(a,h) at r = t − s: both boundary sites k, k+1 are within h of the optimum
(E:fixed-contact, Chapter 15). -/
def Contact (n : Counts) (b : Marks) (t s : Time) (y a : ℤ) (h : ℝ) : Prop :=
  let k := cut n b t s y a
  ((best n b t y a - h : ℝ) : WithBot ℝ) ≤ total n b t s y a k ∧
    ((best n b t y a - h : ℝ) : WithBot ℝ) ≤ total n b t s y a (k+1)

/-- N_r^a(h): the sites through which some path from the two sources earns at least M^a − h
(Chapter 15). -/
def near (n : Counts) (b : Marks) (t s : Time) (y a : ℤ) (h : ℝ) : ℕ :=
  {i : ℤ | ((best n b t y a - h : ℝ) : WithBot ℝ) ≤ total n b t s y a i}.ncard

/-- Y − 1 at a site i: the largest of the four spatial differences of φ used at Chapter 15. -/
def bonds (n : Counts) (b : Marks) (t s : Time) (y a i : ℤ) : ℝ :=
  let k := cut n b t s y a
  max (max |rest n b s i - rest n b s (i-1)| |rest n b s (i+1) - rest n b s i|)
    (max |rest n b s (k+1) - rest n b s k| |rest n b s (k+2) - rest n b s (k+1)|)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- w_p(a) = (1 + |a|)^p. -/
def weight (p : ℕ) (a : ℤ) : ℝ≥0∞ := ENNReal.ofReal ((1 + |(a:ℝ)|) ^ p)

/-- J_p(h) = Σ_a w_p(a) ∫_0^t P(E_r(a,h)) dr (Chapter 15), in ℝ≥0∞. -/
def contactTime (P : Measure Ω) (N : Ω → Counts) (M : Ω → Bits) (t : Time) (y : ℤ)
    (p : ℕ) (h : ℝ) : ℝ≥0∞ :=
  ∑' a : ℤ, weight p a * ∫⁻ s in Set.Ioc (0:ℝ) t,
    P {ω | Contact (N ω) (marks (M ω)) t s.toNNReal y a h}

/-- J_p*(h) = Σ_a w_p(a) ∫_0^t E[1_{E_r(a,h)} N_r^a(h)] dr (Chapter 15). -/
def contactCount (P : Measure Ω) (N : Ω → Counts) (M : Ω → Bits) (t : Time) (y : ℤ)
    (p : ℕ) (h : ℝ) : ℝ≥0∞ :=
  ∑' a : ℤ, weight p a * ∫⁻ s in Set.Ioc (0:ℝ) t, ∫⁻ ω,
    ({ω | Contact (N ω) (marks (M ω)) t s.toNNReal y a h}.indicator
      (fun ω => (near (N ω) (marks (M ω)) t s.toNNReal y a h : ℝ≥0∞)) ω) ∂P

/-- The time spent with a contact at allowance 8z and Y = 1 + bonds > z at some optimal site
(Chapter 15); on z < Y ≤ 2z, 4Y ≤ 8z. -/
def roughTime (P : Measure Ω) (N : Ω → Counts) (M : Ω → Bits) (t : Time) (y : ℤ)
    (p : ℕ) (z : ℝ) : ℝ≥0∞ :=
  ∑' a : ℤ, weight p a * ∫⁻ s in Set.Ioc (0:ℝ) t,
    P {ω | Contact (N ω) (marks (M ω)) t s.toNNReal y a (8*z) ∧
      ∃ i : ℤ, total (N ω) (marks (M ω)) t s.toNNReal y a i =
          ((best (N ω) (marks (M ω)) t y a : ℝ) : WithBot ℝ) ∧
        z < 1 + bonds (N ω) (marks (M ω)) t s.toNNReal y a i}

end IncrementSupply

open IncrementSupply FlatIncrements

/-- E:fixed-priced (Chapter 15) from age one: J_p ≤ C_p T_p exp(C_p h^(1−λ)). -/
def PricedContacts (α : unitInterval) : Prop :=
  ∃ (lam : ℝ) (C : ℕ → ℝ), 0 < lam ∧ lam < 1 ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
      ∀ t : Time, 1 ≤ (t:ℝ) → ∀ n : ℕ, 1 ≤ n → ∀ (p : ℕ) (h : ℝ), 1 ≤ h →
        contactTime P N M t n p h ≤
          ENNReal.ofReal (C p * scale P N M t n p * Real.exp (C p * h ^ (1 - lam)))

/-- E:fixed-pair (Chapter 15) from age one, for J_p*. -/
def PairedContacts (α : unitInterval) : Prop :=
  ∃ (lam : ℝ) (C : ℕ → ℝ), 0 < lam ∧ lam < 1 ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
      ∀ t : Time, 1 ≤ (t:ℝ) → ∀ n : ℕ, 1 ≤ n → ∀ (p : ℕ) (h : ℝ), 1 ≤ h →
        contactCount P N M t n p h ≤
          ENNReal.ofReal (C p * scale P N M t n p * Real.exp (C p * h ^ (1 - lam)))

/-- E:fixed-spatial with m = 1 composed with L:fixed-redraw, in the form used at Chapter 15: for
every ω the rough time at a dyadic level z is paid by J_p* at larger allowances. The constants
may depend on ω. -/
def RoughContacts (α : unitInterval) : Prop :=
  ∀ om : ℝ, 0 < om → om < 1 → ∃ (c : ℝ) (C : ℕ → ℝ), 0 < c ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
      ∀ t : Time, 1 ≤ (t:ℝ) → ∀ n : ℕ, 1 ≤ n → ∀ (p : ℕ) (m : ℕ),
        roughTime P N M t n p (2^m) ≤
          ENNReal.ofReal (C p) * ∑' l : ℕ, (if c * 2^m ≤ 2^l then
            ENNReal.ofReal (Real.exp (-c * (2:ℝ)^((l:ℝ) * (1 - om)))) *
              contactCount P N M t n p (C p * 2^l) else 0)

/-- T:fixed-space, E:fixed-weight from age one (Chapter 15), from the three named contact
estimates. L:fixed-hole is proved inside the unit. -/
def IncrementSupply : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) → PricedContacts.{u} α → PairedContacts.{u} α →
    RoughContacts.{u} α → IncrementWeights.{u} α

end TetrominoDeposition.Cell
