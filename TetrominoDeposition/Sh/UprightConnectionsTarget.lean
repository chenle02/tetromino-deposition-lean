/-
Le Chen. T:sh-order, I10c. Prescribed connections, P:sh-bar-count III.1. Book, Chapters
16 and 20. Statement only.
-/
module

public import TetrominoDeposition.Sh.UprightPathsTarget
public import TetrominoDeposition.Shells.Variables.Scales

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh.Upright

open Graphical Shells Shells.Variables

universe u

/-- The part of L:sh-i9 used in III.1. At fixed t the reader sees one
slab at output zero. Its two signs may use the same clocks. -/
def Steering (v : ℝ) (B : ℝ → ℝ) : Prop :=
  ∃ c C t₁ : ℝ, 0 < c ∧ 0 < C ∧ 0 < t₁ ∧
    ∀ t : Time, t₁ ≤ (t : ℝ) →
      ∃ choose : Bool → Counts → List ℤ,
        (∀ d w, MeasurableSet {n | choose d n = w}) ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (N : Ω → Counts), Clocks P N →
          let word := fun d ω => choose d (fun i r => N ω i (min r t))
          let Z := fun d ω => (word d ω).sum
          let Q := fun d ω => reward (3/4) (word d ω)
          (∀ᵐ ω ∂P, ∀ d, moves (3/4) (N ω) full 0 0 (Ioc 0 t)
            (word d ω) (Z d ω) (Q d ω)) ∧
          (∀ d, Integrable (fun ω => (Z d ω : ℝ)) P) ∧
          c * (B t)^2 ≤ (∫ ω, (Z true ω : ℝ) ∂P) ∧
          (∫ ω, (Z false ω : ℝ) ∂P) ≤ -(c * (B t)^2) ∧
          ∀ d,
            let f := fun ω => Real.exp (c * (|(Z d ω : ℝ)| / (B t)^2 +
              max ((t : ℝ) * v - Q d ω) 0 / B t))
            Integrable f P ∧ (∫ ω, f ω ∂P) ≤ C

/-- The physical interval [e,e+T] has increasing age coordinates
[-(e+T),-e]. Both faces at both ends are available. -/
def inside (e : Time) (T : ℝ) (a b : Layer) : Prop :=
  Anchor.Span a b ∧ -((e : ℝ) + T) ≤ time a ∧ time b ≤ -(e : ℝ)

/-- One measurable success event on the clock record. Only launches in
the closed slab may affect membership on regular clocks. -/
def SlabBound (e : Time) (T err : ℝ) (ok : Counts → Prop) : Prop :=
  ∃ A : Set Counts, MeasurableSet A ∧
    (∀ n m, regular n → regular m →
      (∀ i (t : Time), e ≤ t → (t : ℝ) ≤ (e : ℝ) + T → (ring n i t ↔ ring m i t)) →
      (n ∈ A ↔ m ∈ A)) ∧
    (∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → P.real {ω | N ω ∉ A} ≤ err) ∧
    ∀ n, good n → n ∈ A → ok n

def connect (v : ℝ) (n : Counts) (a b : Layer) (x y : ℤ) (K : ℝ) : Prop :=
  ∃ p, path n a b p ∧ p.start = x ∧ p.finish = y ∧ cost v p ≤ K

/-- L:tt-join. One event works for every subinterval in the specified
duration range and every pair of sites in the same window. -/
def OneScale (v : ℝ) (S : Scales) : Prop :=
  ∀ D : ℝ, 1 ≤ D → ∃ C k : ℝ, 0 < C ∧ 0 < k ∧
    ∀ (e : Time) (z u t : ℝ), 1 ≤ u → S.t₀ ≤ t → C * u^k ≤ t →
      SlabBound.{u} e (D*t) (C * Real.exp (-u)) fun n =>
        ∀ (a b : Layer) (x y : ℤ), inside e (D*t) a b →
          t/2 ≤ time b - time a → time b - time a ≤ 2*t →
          |(x : ℝ) - z| ≤ D * S.W t → |(y : ℝ) - z| ≤ D * S.W t →
          connect v n a b x y (C * S.B t * u^k)

/-- L:tt-long-join. The interval and centres are prescribed before the
event. The lower threshold for r is independent of the real multiplier M. -/
def TwoBins (v : ℝ) (S : Scales) : Prop :=
  ∀ D : ℝ, 1 ≤ D → ∃ C c ν r₁ : ℝ, 0 < C ∧ 0 < c ∧ 0 < ν ∧ S.t₀ ≤ r₁ ∧
    ∀ (e : Time) (r M z₁ z₂ : ℝ), r₁ ≤ r → 1 ≤ M → |z₁ - z₂| ≤ D * M * S.W r →
      SlabBound.{u} e (M*r) (C * Real.exp (-(c * M^ν))) fun n =>
        ∀ (a b : Layer) (x y : ℤ), Anchor.Span a b →
          time a = -((e : ℝ) + M*r) → time b = -(e : ℝ) →
          |(x : ℝ) - z₁| ≤ S.W r → |(y : ℝ) - z₂| ≤ S.W r →
          connect v n a b x y (C * M * S.B r)

end TetrominoDeposition.Sh.Upright

namespace TetrominoDeposition.Sh

open Shells.Variables

/-- I10a, the physical scales of I10b and the choices of I9b suffice.
The same speed and the same scale enter both conclusions. -/
def UprightConnections.{u} : Prop :=
  UprightPaths.{u} → ∀ (g : ℝ → ℝ) (S : Scales), S.Physical g →
    Upright.Steering.{u} (g 0) S.B →
    Upright.OneScale.{u} (g 0) S ∧ Upright.TwoBins.{u} (g 0) S

end TetrominoDeposition.Sh
