/-
Le Chen. F12c disjoint launch certificates (consumer specialization of L:power-disjoint).
Book, Chapter 15 (statement, proof). Events are flat heights at two fixed output sites on
deterministic windows, possibly overlapping, (s, t] with integer thresholds; strict real
thresholds use Int.floor Z + 1 (including negative Z). A certificate is a finite set S of
observed launch keys scored ALONE by folding readRow from initialLine 0 over a time-ordered
list of its keys. Serves consumers at Chapter 15.
-/
module

public import TetrominoDeposition.Cell.WordDualityTarget
public import TetrominoDeposition.Cell.PassageTarget
public import TetrominoDeposition.Cell.DescendantTarget
public import TetrominoDeposition.Statement

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Cell

open Graphical

universe u

namespace DisjCert

/-- Key k is an observed launch at site k.1 in (s, t] by the index bounds between
counts at s and t — the exact index-bounds form of `Competition.schedule`. -/
def ObsIn (n : Counts) (s t : Time) (k : Key) : Prop :=
  n k.1 s ≤ k.2 ∧ k.2 < n k.1 t

/-- Certificate S at parameters (y, s, t, z): every key of S is an observed
launch in (s, t] by index bounds, and some list L of exactly the keys of S with
strictly descending timestamps `stamp n t` folds from `initialLine 0` to a value
>= z at output y. Score is computed on S alone, never on the full field. -/
def Cert (n : Counts) (b : Bits) (y : ℤ) (s t : Time) (z : ℤ) (S : Finset Key) : Prop :=
  (∀ k ∈ S, ObsIn n s t k) ∧
  ∃ L : List Key,
    (∀ k, k ∈ L ↔ k ∈ S) ∧
    L.Pairwise (fun a b => stamp n t b < stamp n t a) ∧
    (z : ℝ) ≤ ((Competition.letters b L).foldr Competition.readRow (initialLine 0)) y

/-- Flat height at output y at time t evolved from initialLine 0 at time s. -/
def FlatScore (n : Counts) (b : Bits) (s t : Time) (y : ℤ) : ℝ :=
  flow realStep n (marks b) s (initialLine 0) t y

end DisjCert

/-- Consumer specialization of L:power-disjoint (Chapter 15) at the two consumer forms (Chapter
15): fixed outputs y₁, y₂, free flat inputs on Ioc windows (s₁, t₁] and (s₂, t₂], integer
thresholds z₁, z₂, and disjoint finite sets of observed launches scored alone. Parameters
before Ω; ENNReal outer-measure bound with no measurability hypothesis and no hypothesis on
the inequality itself. -/
def PowerDisjoint : Prop :=
  ∀ (α : unitInterval), 0 < (α : ℝ) →
    ∀ (y₁ y₂ : ℤ) (s₁ t₁ s₂ t₂ : Time), s₁ ≤ t₁ → s₂ ≤ t₂ →
    ∀ (z₁ z₂ : ℤ),
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B →
        P {ω : Ω | ∃ (S₁ S₂ : Finset Key),
            Disjoint S₁ S₂ ∧
            DisjCert.Cert (N ω) (B ω) y₁ s₁ t₁ z₁ S₁ ∧
            DisjCert.Cert (N ω) (B ω) y₂ s₂ t₂ z₂ S₂} ≤
          P {ω : Ω | (z₁ : ℝ) ≤ DisjCert.FlatScore (N ω) (B ω) s₁ t₁ y₁} *
          P {ω : Ω | (z₂ : ℝ) ≤ DisjCert.FlatScore (N ω) (B ω) s₂ t₂ y₂}

end TetrominoDeposition.Cell
