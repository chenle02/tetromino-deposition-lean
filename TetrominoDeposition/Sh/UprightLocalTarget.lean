/-
Le Chen. T:sh-order, I10f. Locality and association in P:sh-bar-count IV.1. Book, Chapter
20. L:tt-association and P:tt-force in Chapter 16. Statement only.
-/
module

public import TetrominoDeposition.Sh.UprightSlabCostsTarget

@[expose] public section
noncomputable section

open MeasureTheory Function Set
open scoped NNReal

namespace TetrominoDeposition.Sh.Upright

open Graphical Shells Shells.Variables

universe u

/-- All pairs in I have connections inside J. The gain threshold is h. -/
def boxGain (v h : ℝ) (a b : Layer) (I J : Set ℤ) (n : Counts) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, ∃ p, path n a b p ∧ p.start = i ∧ p.finish = j ∧
    p.Confined none J ∧ cost v p ≤ -h

/-- A strict loss with free terminal site. J = univ removes confinement. -/
def boxLoss (v h : ℝ) (a b : Layer) (I J : Set ℤ) (n : Counts) : Prop :=
  ∀ p, path n a b p → p.start ∈ I → p.Confined none J → h < cost v p

/-- All times at only the indicated sites. -/
def siteData (J : Set ℤ) (n : Counts) : J → Time → ℕ := fun i => n i.val

/-- The counting records of the launches in the closed box. Subtracting
the left limit retains any ring at e, even if the tested face ignores it. -/
def boxData (e : Time) (t : ℝ) (J : Set ℤ) (n : Counts) : J → Time → ℕ :=
  fun i u => n i.val (min u (e + t.toNNReal)) -
    (if 0 < e then leftLim (n i.val) e else 0)

def ReadsBox (e : Time) (t : ℝ) (J : Set ℤ) (E : Counts → Prop) : Prop :=
  ∃ A : Set (J → Time → ℕ), MeasurableSet A ∧
    ∀ n, regular n → (boxData e t J n ∈ A ↔ E n)

/-- Adding launches, at any sites and times, on ordinary regular records. -/
def adds (n m : Counts) : Prop :=
  regular n ∧ regular m ∧ ∀ i u, ring n i u → ring m i u

/-- The product lower bound tests monotonicity in the underlying clocks. -/
def AssociatedClocks : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N →
    ∀ (ι : Type) [Fintype ι] (up : Bool) (E : ι → Set Counts),
      (∀ i, MeasurableSet (E i)) →
      (∀ i n m, adds n m → if up then (n ∈ E i → m ∈ E i) else (m ∈ E i → n ∈ E i)) →
      (∏ i, P.real {ω | N ω ∈ E i}) ≤ P.real {ω | ∀ i, N ω ∈ E i}

/-- Each paid decision contributes at least 3/4, and moves by at most one. -/
def reachBox (I : Set ℤ) (x : ℝ) : Set ℤ :=
  {j | ∃ i ∈ I, |j-i| ≤ (⌈4*x/3⌉₊ : ℤ)}

/-- Monotonicity, local readings and the exact finite enlargement. -/
structure BoxLaws : Prop where
  measurable : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N → ∀ e t (J : Set ℤ), 0 < t → J.Finite →
    AEMeasurable (boxData e t J ∘ N) P
  monotone : ∀ (v h : ℝ) (a b : Layer), Anchor.Span a b →
    ∀ (I J : Set ℤ) (n m : Counts), adds n m →
      (boxGain v h a b I J n → boxGain v h a b I J m) ∧
      (boxLoss v h a b I J m → boxLoss v h a b I J n)
  confined : ∀ (e : Time) (t v h : ℝ) (a b : Layer), 0 < t → panel e 1 t a b →
    ∀ I J : Set ℤ, I ⊆ J → J.Finite →
      ReadsBox e t J (boxGain v h a b I J) ∧ ReadsBox e t J (boxLoss v h a b I J) ∧
      ∀ n, boxLoss v h a b I univ n → boxLoss v h a b I J n
  unrestricted : ∀ (e : Time) (t v h : ℝ) (a b : Layer), 0 < t → panel e 1 t a b →
    ∀ I : Set ℤ, I.Finite →
      let x := v*t-h
      (0 < x → (reachBox I x).Finite ∧
        ReadsBox e t (reachBox I x) (boxLoss v h a b I univ) ∧
        ∀ n, regular n → (boxLoss v h a b I univ n ↔ boxLoss v h a b I (reachBox I x) n)) ∧
      (x ≤ 0 → ∀ n, regular n → (boxLoss v h a b I univ n ↔ I = ∅))

/-- Even a measurable reader of all times at the sites of the prescribed
box cannot agree almost surely with unrestricted loss. -/
def LossNotLocal (S : Scales) (v : ℝ) : Prop :=
  ∀ A H D : ℝ, 0 < A → 0 < H → A < D →
    ∃ t₁ : ℝ, S.t₀ ≤ t₁ ∧ ∀ t : ℝ, t₁ ≤ t → ∀ (e : Time) (a b : Layer),
      panel e 1 t a b → ∀ z : ℝ,
      let I := siteWindow z (A*S.W t)
      let J := siteWindow z (D*S.W t)
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N →
        ¬ ∃ E : Set (J → Time → ℕ), MeasurableSet E ∧
          ∀ᵐ ω ∂P, siteData J (N ω) ∈ E ↔ boxLoss v (H*S.B t) a b I univ (N ω)

end TetrominoDeposition.Sh.Upright

namespace TetrominoDeposition.Sh

open Shells.Variables

/-- P:sh-bar-count IV.1, separate from the two positive probability bounds. -/
structure UprightLocal.{u} : Prop where
  association : Upright.AssociatedClocks.{u}
  boxes : UprightPaths.{u} → Upright.BoxLaws.{u}
  loss : UprightPaths.{u} → ∀ (S : Scales) (g : ℝ → ℝ), S.Physical g →
    Upright.Speed.{u} g → Upright.LossNotLocal.{u} S (g 0)

end TetrominoDeposition.Sh
