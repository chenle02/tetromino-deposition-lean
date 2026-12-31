/-
Le Chen. First statement only: L:mix-options (E:mix-68, E:mix-69), the
two witnesses and the six options at a cut of positive weight, with constants and thresholds
common to all fractions 0 < α ≤ 1. Every probability and every "almost every ω" is for the law
of the clocks of X. "Almost every cut" is for the measure ν of the family. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Exchange.OptionsTarget
public import TetrominoDeposition.Mix.NearCutsTarget

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Mix

open Ages (Diagram)
open Exchange
open Shells

section OneDiagram

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- The set 𝓑 of cuts: the sticky time t = α o.1 is between n^(1-ρ/8) and N/2, and the site is
within n^4. The first coordinate of a cut is the physical time, and the horizon is hor n = N/α. -/
def stickyBulk (hor : ℕ → ℝ) (n : ℕ) (ρ : ℝ) : Set Cut :=
  {o | (n : ℝ) ^ (1 - ρ/8) ≤ X.α * o.1 ∧ o.1 ≤ hor n / 2 ∧ |(o.2 : ℝ)| ≤ (n : ℝ) ^ (4 : ℝ)}

/-- The system of the sample ω at the cut o, with the clock field Y in coordinates of the cut. -/
def cutSystem (hor : ℕ → ℝ) (n : ℕ) (l : Ordered.Offers) (o : Cut) (ω : S) (Y : Cell.AxisZ) :
    System :=
  ⟨X.N ω, X.B ω, hor n, l, o, Y⟩

/-- The slack cap L = log^4(2+n) of the book, in launches. -/
def cutSlack (n : ℕ) : ℝ := Real.log (2 + n) ^ 4 / X.d

/-- The conclusion at one cut. There are two witnesses at slack L. No option raises a class maximum
by more than 1 + 2 log^3(2+n) in sticky units, and every option path of slack at most 5L is within w
of the cut on all its layers there. The witnesses do not depend on a radius. -/
def CutOptions (hor : ℕ → ℝ) (n : ℕ) (l : Ordered.Offers) (w : ℝ) (o : Cut) (ω : S) : Prop :=
  PathsAt (X.N ω) (X.B ω) (hor n) l o (cutSlack X n) ∧
    ∀ Y, (cutSystem X hor n l o ω Y).Admissible →
      (cutSystem X hor n l o ω Y).NearCut (cutSlack X n) ((1 + 2 * Real.log (2 + n) ^ 3) / X.d) w

/-- The motion near one cut, at every dyadic radius r in 𝓓. If the path estimate of
L:mix-shell-offers holds at r for the six options, then the option paths of slack at most 5L stay
within Λ A_r² for the sticky times up to 8r, and within w₀ A_r² at the distance hr, for h ≤ δ. -/
def CutMotion (A : ℝ → ℝ) (hor : ℕ → ℝ) (n : ℕ) (l : Ordered.Offers) (ρ T K Λ δ w₀ : ℝ) (o : Cut)
    (ω : S) : Prop :=
  ∀ Y, (cutSystem X hor n l o ω Y).Admissible →
    ∀ j ∈ Variables.indices (1 - ρ/2) (1 - ρ/4) n,
      let r := Variables.radius j
      (∀ o' ∈ sixOptions, OfferedPaths Y o' (rawSpeed X) (r / X.α) (A r ^ 2) (A r / X.d) T K Λ δ
        (w₀/2) ((n : ℝ) ^ (6 : ℝ) / X.α) ((n : ℝ) ^ (6 : ℝ))) →
      ∀ h : ℝ, 0 < h → h ≤ δ → h ≤ 8 →
        (cutSystem X hor n l o ω Y).Stays (cutSlack X n) (8 * (r / X.α)) (Λ * A r ^ 2)
          (h * (r / X.α)) (w₀ * A r ^ 2)

end OneDiagram

/-- **L:mix-options.** N = n^(1+ζ) is the sticky horizon, C₀ = 4 and c₀ = 1/4. The bound ρ₀ depends
on the constants of E:mix-43 only, and the power c on ρ and ζ also. The thresholds n₀ and
n₁(T, K, Λ, δ, w₀) come before the fraction, the clocks, the good set, g, the list and the offers.
For each list one measurable event E of probability at most n^(-c) is discarded, and one measurable
set Z of pairs (cut, ω) that is null at almost every cut off E.
First: outside both, every cut of 𝓑 with weight has the witnesses, and the option paths of slack at
most 5L are within n^(-c) A² of it, with A at the least radius n^(1-ρ/2) (E:mix-68).
Second: they have the motion bound at each radius that passes the test.
Third: the mean of the sticky weight that is discarded is at most n^(-c) (E:mix-69). -/
def UniformOptions.{v} : Prop :=
  ∀ a b R t₀ : ℝ, PowerRatioWith.{v} a b R t₀ → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ < 1/2 ∧
    ∀ ρ ζ : ℝ, 0 < ρ → ρ ≤ ρ₀ → 0 < ζ → ζ ≤ ρ →
      ∃ (c : ℝ) (n₀ : ℕ) (n₁ : ℝ → ℝ → ℝ → ℝ → ℝ → ℕ), 0 < c ∧ 1 ≤ n₀ ∧
        ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (hor : ℕ → ℝ) (good : Set S),
          GoodSetP X.law X.N X.B hor good → ∀ A : ℝ → ℝ, ScaleFrom X t₀ A →
          ∀ n : ℕ, n₀ ≤ n → X.α * hor n = (n : ℝ) ^ (1 + ζ) →
          ∀ g ∈ Icc 0 (gapPower a b * min (ρ/16) (ζ/8)), ∀ l : Ordered.Offers,
            CutLists 4 (1/4) n (A n ^ 2) g l →
            let F := stickyFamily X hor good
            let s := F.sample n l
            let B := stickyBulk X hor n ρ
            ∃ (E : Set S) (Z : Set (Cut × S)),
              MeasurableSet E ∧ X.law.real E ≤ (n : ℝ) ^ (-c) ∧ MeasurableSet Z ∧
              (∀ᵐ o ∂(F.ν n).restrict B, X.law {ω | (o, ω) ∈ Z ∧ ω ∉ E} = 0) ∧
              (∀ ω ∉ E, ∀ o ∈ B, (o, ω) ∉ Z → 0 < s.weight o ω →
                CutOptions X hor n l ((n : ℝ) ^ (-c) * A ((n : ℝ) ^ (1 - ρ/2)) ^ 2) o ω) ∧
              (∀ T K Λ δ w₀ : ℝ, 8 ≤ T → 0 < K → 0 < δ → 0 < w₀ → n₁ T K Λ δ w₀ ≤ n →
                ∀ ω ∉ E, ∀ o ∈ B, (o, ω) ∉ Z → 0 < s.weight o ω →
                  CutMotion X A hor n l ρ T K Λ δ w₀ o ω) ∧
              ∫⁻ ω, stickyMass X F n s {o | o ∉ B ∨ ω ∈ E ∨ (o, ω) ∈ Z} ω ∂X.law ≤
                ENNReal.ofReal ((n : ℝ) ^ (-c))

/-- L:mix-options from the witnesses and the gradients (D2), the diameter (L:mix-a52, C10) and the
weights of D3. The total weight has all moments, which gives the discarded mass. -/
def CutOptionsSupply.{v} : Prop :=
  UniformScale.{v} → CutGradients.{v} → CutWitness.{v} → UniformDiameter.{v} →
    UniformCutWeights.{v} → UniformLateCuts.{v} → UniformOptions.{v}

end TetrominoDeposition.Mix
