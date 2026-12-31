/-
Le Chen. T:sh-order, I11a. Ordinary intervals in P:sh-bar-count. Book, Chapter 20. The
cost input is III.3, Chapter 16. Statement only.
-/
module

public import TetrominoDeposition.Sh.UprightConnectionsTarget
public import TetrominoDeposition.Shells.Dual.Truncated
public import TetrominoDeposition.Shells.Interior.SlabCost

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Upright

open Graphical Shells Shells.Variables

universe u

/-- A supporting line touches the finite dual at w. Where the full
dual is infinite there is no constraint on the affine minorant. -/
def supports (g : ℝ → ℝ) (w p : ℝ) : Prop :=
  BddAbove (Dual.values g w) ∧ ∀ z, BddAbove (Dual.values g z) →
    Dual.phi g w + p * (z-w) ≤ Dual.phi g z

def cone (g : ℝ → ℝ) (q l : ℝ) : Prop :=
  0 < q ∧ 0 < l ∧ supports g q l

def continued (g : ℝ → ℝ) (q l w : ℝ) : ℝ :=
  if |w| ≤ q then Dual.phi g w else Dual.phi g q + l * (|w| - q)

/-- The two slopes are ±l. At duration zero the cost remains finite. -/
def shape (g : ℝ → ℝ) (q l h d : ℝ) : ℝ :=
  if h = 0 then l * |d| else h * continued g q l (d/h)

/-- The exponent and the separation factor are chosen before the
continuation. The half bound holds for every supporting slope. -/
def SupportBounds (S : Scales) (g : ℝ → ℝ) : Prop :=
  ∃ (B₀ w₀ : ℝ) (m : ℕ), 1 < B₀ ∧ 0 < w₀ ∧ 1 ≤ m ∧
    ∀ q l, cone g q l →
      (∀ w, |w| ≤ q → BddAbove (Dual.values g w)) ∧
      (∀ h d, 0 ≤ h → shape g q l h d = Dual.Phi g l h d ∧ 0 ≤ shape g q l h d) ∧
      (∀ h t d, 0 ≤ h → h ≤ t → shape g q l t d ≤ shape g q l h d) ∧
      (∃ L : ℝ, 0 < L ∧ ∀ h t x y, 0 ≤ h → 0 ≤ t →
        |shape g q l h x - shape g q l t y| ≤ L * (|h-t| + |x-y|)) ∧
      ∀ δ : ℝ, 0 < B₀ * δ → B₀ * δ < min q w₀ →
        (∀ w, |w| ≤ δ →
          (∃ p, supports g w p) ∧
          ∀ p, supports g w p → ∀ z,
            Dual.phi g w + p * (z-w) ≤ continued g q l z ∧
            (B₀ * |w| ≤ |z| → Dual.phi g w + p * (z-w) ≤ continued g q l z / 2)) ∧
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ h : ℝ in atTop, ∀ d : ℝ,
          (S.W h ≤ |d| → c * S.B h * |d| / S.W h ≤ shape g q l h d) ∧
          (|d| ≤ δ*h → h * Dual.phi g (d/h) ≤ C * S.B h * (1 + |d| / S.W h)^m)

/-- III.3 on the actual bar histories. At a missing pair the lower
bound is automatic. In the upper cone an actual connection is required. -/
def CostComparison (S : Scales) (g : ℝ → ℝ) (q l ε C : ℝ) (k : ℕ)
    (e : Time) (T z y : ℝ) (n : Counts) : Prop :=
  ∀ a b, inside e T a b → time a < time b → ∀ i j : ℤ,
    let h := time b - time a
    let d := (j : ℝ) - i
    let U := Interior.allowance S T z y h i j
    (∀ p, path n a b p → p.start = i → p.finish = j →
      (1-ε) * shape g q l h d - C * S.errB h * U^k ≤ cost (g 0) p) ∧
    (|d| ≤ q*h → C * U^k ≤ h →
      connect (g 0) n a b i j ((1+ε) * h * Dual.phi g (d/h) + C * S.errB h * U^k))

/-- Input from I10e. The event precedes the choice of sites and times. -/
def SlabCosts (S : Scales) (g : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, ε ∈ Ioo (0 : ℝ) (1/4) →
    ∃ (q l C : ℝ) (k : ℕ), cone g q l ∧ 1 ≤ C ∧ 1 ≤ k ∧
      ∀ (e : Time) (T z y : ℝ), 1 ≤ T → 1 ≤ y →
        SlabBound.{u} e T (C * Real.exp (-y)) (CostComparison S g q l ε C k e T z y)

/-- Every pair of visits on every eligible subinterval, on either face.
The cost of a portion excludes the starting offer. -/
def Portions (S : Scales) (v s A : ℝ) (p : History) : Prop :=
  ∀ a b, p.On none a → p.On none b → a ≤ b →
    let h := time b - time a
    s ≤ h →
      |cost v (p.restrict a b)| ≤ A * S.B h ∧
      ∀ c d, p.On none c → p.On none d → c ∈ Icc a b → d ∈ Icc a b →
        |(p.site c : ℝ) - p.site d| ≤ A * S.W h

/-- None allows any finish. A specified finish is compared only with
paths between those same two sites on those same layers. -/
def entry (n : Counts) (a b : Layer) (i : ℤ) (j : Option ℤ) (p : History) : Prop :=
  path n a b p ∧ p.start = i ∧ ∀ x, j = some x → p.finish = x

def EntryBounds (S : Scales) (v s K A : ℝ) (n : Counts) (a b : Layer)
    (i : ℤ) (j : Option ℤ) : Prop :=
  let P := entry n a b i j
  (∃ p, P p ∧ (∀ r, P r → pay r ≤ pay p) ∧ |cost v p| ≤ A * S.B (time b - time a)) ∧
  ∀ p, P p → (∀ r, P r → pay r ≤ pay p + K * S.B s) → Portions S v s A p

/-- The list and its real offers can be chosen on the event. Only the
entry used by the contender must satisfy the geometry. -/
def OrdinarySlab (S : Scales) (v K C : ℝ) (p P : ℕ) (e : Time) (T z y : ℝ)
    (n : Counts) : Prop :=
  ∀ D s : ℝ, 1 ≤ D → S.t₀ ≤ s →
    let L := y + Real.log (2 + T/s) + Real.log (2 + D)
    C * L^P ≤ s →
    ∀ a b, inside e T a b →
      let q := time b - time a
      s ≤ q → q ≤ T →
        (∀ i : ℤ, |(i : ℝ) - z| ≤ D * S.W T →
          EntryBounds S v s K (C * L^p) n a b i none ∧
          ∀ j : ℤ, |(j : ℝ) - i| ≤ K * S.W q →
            EntryBounds S v s K (C * L^p) n a b i (some j)) ∧
        ∀ k pairs (A : Tickets k) r, contender n a b (price pairs A) (K * S.B s) r →
          |(r.start : ℝ) - z| ≤ D * S.W T →
          (pairs = true → |(r.finish : ℝ) - r.start| ≤ K * S.W q) →
          Portions S v s (C * L^p) r

def Intervals (S : Scales) (v : ℝ) : Prop :=
  ∀ K : ℝ, 1 ≤ K →
    ∃ (C : ℝ) (p P : ℕ), 1 ≤ C ∧ 1 ≤ p ∧ 1 ≤ P ∧ (p : ℝ) < P * (1 - 2*S.b) ∧
      ∀ (e : Time) (T z y : ℝ), S.t₀ ≤ T → 1 ≤ y →
        SlabBound.{u} e T (C * Real.exp (-y)) (OrdinarySlab S v K C p P e T z y)

end TetrominoDeposition.Sh.Upright

namespace TetrominoDeposition.Sh

open Shells Shells.Variables

/-- The support estimates use only physical scales and an even convex
speed. The random interval assertion also uses I10a and III.3. -/
structure UprightOrdinary.{u} : Prop where
  support : ∀ (S : Scales) (g : ℝ → ℝ), Dual.Standing S g → Upright.SupportBounds S g
  intervals : UprightPaths.{u} → ∀ (S : Scales) (g : ℝ → ℝ), Dual.Standing S g →
    Upright.SlabCosts.{u} S g → Upright.Intervals.{u} S (g 0)

end TetrominoDeposition.Sh
