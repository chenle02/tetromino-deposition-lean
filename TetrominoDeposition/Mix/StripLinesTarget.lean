/-
Le Chen. Statement only: prescribed costs along one or two lines,
L:mix-a71 with the tests L:mix-lines and the costs L:mix-a70 inside its proof. The constants
are common to all fractions 0 < α ≤ 1. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Shells.LinesTarget
public import TetrominoDeposition.Mix.PathCostTarget
public import TetrominoDeposition.Mix.RepeatTarget
public import TetrominoDeposition.Mix.DiameterTarget
public import TetrominoDeposition.Mix.RadiiTarget

@[expose] public section
noncomputable section

open MeasureTheory Set Function

namespace TetrominoDeposition.Mix

open Ages (Diagram)
open Cell (AxisZ Tag)
open Shells
open Shells.Diameter (Region)
open Shells.Lines (Clock Agree Coupled Adds Change Datum Allowed)

/-! ### One strip

This is `Shells.Lines.Prescribed` at one radius, with the units of space and of cost apart. The
radius r is a physical duration, w is the unit of space and b the unit of cost, in launches. For a
fraction α they are r/α, A_r² and A_r/d, and w is b² only at α = 1. -/

/-- On all its layers p is within e of the line, in units w. -/
def NearLine (w a r d e : ℝ) (l : Datum) (p : History) : Prop :=
  ∀ c, p.On none c → |(p.site c : ℝ) / w - l.at d ((time c - a) / r)| ≤ e

/-- Conclusion 1: a crossing between the rounded ends, in the changed clocks X. -/
def FollowsLine (w b v a r d e s : ℝ) (l : Datum) (X : AxisZ) : Prop :=
  ∃ p : History, p.Across X none (before a) (before (a + d * r)) ∧
    p.start = round (w * l.1) ∧ p.finish = round (w * l.2.1) ∧
    NearLine w a r d e l p ∧ p.cost v ≤ (-s + l.2.2 + e) * b

/-- Conclusion 2: a segment that uses an added launch, also by a stay, and has cost at most
(-s + H) b takes nearly the whole strip, near one line, at nearly full cost. -/
def SingleLine (w b v a r d e s H : ℝ) {k : ℕ} (l : Fin k → Datum) (N : Set (ℝ × Tag))
    (X : AxisZ) : Prop :=
  ∀ p : History, p.Valid X none → before a ≤ p.first → p.last ≤ after (a + d * r) →
    (∃ q ∈ N, p.Uses q.1 q.2) → p.cost v ≤ (-s + H) * b →
      time p.first ≤ a + e * r ∧ a + (d - e) * r ≤ time p.last ∧
        ∃ i, NearLine w a r d e (l i) p ∧ (-s + (l i).2.2 - e) * b ≤ p.cost v

/-- The strips [a, a + d r], with the common sites |i| ≤ (D + 1) w. The saving s comes before the
place a, the change before the coupling, and the input event G before the lines. The set 𝒜 of
successes is measurable in the clocks, the lines, the offsets and the randomness together. All
clocks are regular records, points of the type `Clock`, and Θ is a law on families of them. -/
def LinesAt (μ : Measure AxisZ) (v r w b d D δ H e η C : ℝ) : Prop :=
  ∃ s : ℝ, 10 * H ≤ s ∧ s ≤ C ∧
  ∀ a : ℝ, let Q := Region.mk a (a + d * r) (siteWindow 0 ((D + 1) * w))
    ∃ (V : Type) (_ : MeasurableSpace V) (ρ : Measure V) (_ : IsProbabilityMeasure ρ)
      (pts : Clock → V → Set (ℝ × Tag)) (c : Clock → V → Clock), Change Q pts c ∧
    ∀ (ι : Type) [Fintype ι], Fintype.card ι ≤ 4 →
    ∀ (Θ : Measure (ι → Clock)) [IsProbabilityMeasure Θ], Coupled Θ μ Q →
      (∀ᵐ z ∂Θ.prod ρ, ∀ i, Adds (pts (z.1 i) z.2) (z.1 i) (c (z.1 i) z.2)) ∧
      (Θ.prod ρ).map (fun z i => c (z.1 i) z.2) ≤ ENNReal.ofReal C • Θ ∧
      ∃ G : Set (ι → Clock), MeasurableSet G ∧ 1 - η ≤ Θ.real G ∧
        (∀ Z Z', (∀ i, Agree (Region.mk a (a + d * r) univ) (Z i).1 (Z' i).1) →
          (Z ∈ G ↔ Z' ∈ G)) ∧
        ∀ k : ℕ, k = 1 ∨ k = 2 →
          ∃ 𝒜 : Set ((ι → Clock) × (Fin k → Datum) × V), MeasurableSet 𝒜 ∧
            (∀ z ∈ 𝒜, ∀ i, let X := (c (z.1 i) z.2.2).1
              (∀ j, FollowsLine w b v a r d e s (z.2.1 j) X) ∧
              SingleLine w b v a r d e s H z.2.1 (pts (z.1 i) z.2.2) X) ∧
            ∀ᵐ Z ∂Θ, Z ∈ G → ∀ l : Fin k → Datum, Allowed D δ d l →
              1 / C ≤ ρ.real {x | (Z, l, x) ∈ 𝒜}

/-- **L:mix-a71.** The strip has the sticky duration d r, with d = 1 or 1/2. The bound C on the
density and on the saving, and the first radius r₀, come before the fraction, the clocks, the
radius and the scale. The saving s may depend on them. -/
def UniformLines.{v} : Prop :=
  ∀ d : ℝ, d = 1 ∨ d = 1/2 → ∀ D δ H e η : ℝ, 2 ≤ D → 0 < δ → δ < 1 → D + 1 < H →
    0 < e → e < δ/20 → 0 < η → η < 1 →
      ∃ C r₀ : ℝ, 1 ≤ C ∧ 1 ≤ r₀ ∧
        ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (r A : ℝ), r₀ ≤ r → IsScale X r A →
          LinesAt (filmLaw X) (rawSpeed X) (r / X.α) (A ^ 2) (A / X.d) d D δ H e η C

/-- L:mix-a71 from E:mix-43, L:mix-cost (C6), the cost shape E:mix-54 and the gain of L:mix-a46.
The insertion of launches (L:mix-insert, L:tt-add), the cutting of paths and the law of the clocks
are proved, so they are not inputs. -/
def StripLinesSupply.{v} : Prop :=
  UniformScale.{v} → UniformPowerRatio.{v} → UniformCosts.{v} → UniformSupportLines.{v} →
    UniformBoxGain.{v} → UniformLines.{v}

end TetrominoDeposition.Mix
