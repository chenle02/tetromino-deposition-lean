/-
Le Chen. Statement only: meetings and separation at many radii around one
cut, L:mix-many. The constants are common to all fractions 0 < α ≤ 1. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Exchange.OptionsManyTarget
public import TetrominoDeposition.Mix.CutRadiiTarget
public import TetrominoDeposition.Mix.InsideTarget

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix

open Ages (Diagram)
open Exchange
open Shells

section OneDiagram

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

open scoped Classical in
/-- The conclusion at one cut. For at least a fraction 1 - ε of the dyadic radii r of 𝓓, any two
ordinary paths of one class within D₀ A_r² of the cut on [-8r, 8r] have two properties. At slack
ξ A_r they meet in every interval of length r/16 in [-4r, 4r]. At slack ξ' A_r they are within
w₀ A_r² / 10 of each other at the cut. Times are sticky here, and a cost A_r is A_r/d launches. -/
def CutMeetings (A : ℝ → ℝ) (hor : ℕ → ℝ) (n : ℕ) (l : Ordered.Offers) (ρ ε D₀ ξ ξ' w₀ : ℝ)
    (o : Cut) (ω : S) : Prop :=
  ∀ Y, (cutSystem X hor n l o ω Y).Admissible →
    let I := Variables.indices (1 - ρ/2) (1 - ρ/4) n
    let Good := fun j => let r := Variables.radius j
      (cutSystem X hor n l o ω Y).MeetsMany (r / X.α) (A r ^ 2) (A r / X.d) D₀ ξ ξ' w₀
    ((I.filter fun j => ¬ Good j).card : ℝ) ≤ ε * I.card

end OneDiagram

/-- **L:mix-many**, E:mix-70. The slack ξ comes before the separation w₀, and ξ' ≤ ξ, the power c
and the threshold n₀ after it. All of them come before the fraction, the clocks, the good set, the
scale, g, the list and the offers. For each list one measurable event E of samples ω is discarded.
Its probability under the law of X is at most n^(-c), and so is the integral over E of the total
sticky weight. Off E the conclusion holds at every cut of 𝓑 that has the two witnesses of slack
L = log^4(2+n). By L:mix-options these are the cuts of 𝓑 with weight, outside its exceptions. -/
def UniformCutMeetings.{v} : Prop :=
  ∀ a b R t₀ : ℝ, PowerRatioWith.{v} a b R t₀ →
    ∀ ρ ζ D₀ ε : ℝ, 0 < ρ → ρ < 1/2 → 0 < ζ → ζ ≤ ρ → 1 ≤ D₀ → 0 < ε → ε < 1 →
      ∃ ξ : ℝ, 0 < ξ ∧ ξ ≤ 1 ∧ ∀ w₀ : ℝ, 0 < w₀ →
        ∃ (ξ' c : ℝ) (n₀ : ℕ), 0 < ξ' ∧ ξ' ≤ ξ ∧ 0 < c ∧ 1 ≤ n₀ ∧
          ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (hor : ℕ → ℝ) (good : Set S),
            GoodSetP X.law X.N X.B hor good → ∀ A : ℝ → ℝ, ScaleFrom X t₀ A →
            ∀ n : ℕ, n₀ ≤ n → X.α * hor n = (n : ℝ) ^ (1 + ζ) →
            ∀ g ∈ Icc 0 (gapPower a b * min (ρ/16) (ζ/8)), ∀ l : Ordered.Offers,
              CutLists 4 (1/4) n (A n ^ 2) g l →
              let F := stickyFamily X hor good
              ∃ E : Set S, MeasurableSet E ∧ X.law.real E ≤ (n : ℝ) ^ (-c) ∧
                ∫⁻ ω in E, stickyMass X F n (F.sample n l) univ ω ∂X.law ≤
                  ENNReal.ofReal ((n : ℝ) ^ (-c)) ∧
                ∀ ω ∉ E, ∀ o ∈ stickyBulk X hor n ρ,
                  PathsAt (X.N ω) (X.B ω) (hor n) l o (cutSlack X n) →
                    CutMeetings X A hor n l ρ ε D₀ ξ ξ' w₀ o ω

/-- L:mix-many from the meetings inside a cylinder (L:mix-a59, C12), the conditional count
(L:mix-a62, D5), the regular radii and the refill (L:mix-cut-radii, L:mix-cut-rejoin) and the
weights (E:mix-66, D3). -/
def CutMeetingsSupply.{v} : Prop :=
  UniformScale.{v} → UniformPowerRatio.{v} → UniformInside.{v} → UniformMeetingCount.{v} →
    UniformCutRadii.{v} → CutRejoin.{v} → UniformCutWeights.{v} → UniformCutMeetings.{v}

end TetrominoDeposition.Mix
