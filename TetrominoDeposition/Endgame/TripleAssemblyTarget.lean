/-
Le Chen. Common laws for the two normalized triples in L:tt-double. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleOffersTarget

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped NNReal

namespace TetrominoDeposition.Endgame

open Graphical

namespace Triple

/-- Second row, initial walk, age-n gains at all sites and age-2n gain at zero. -/
abbrev MiddleSample := Offers.Row × Profile ℝ × Profile ℝ × ℝ

/-- Second row, fresh walk and full second-interval gain at zero. -/
abbrev FreshSample := Offers.Row × Profile ℝ × ℝ

/-- Y° for a walk pinned at the origin. -/
def profile (s : MiddleSample) (i : ℤ) : ℝ :=
  s.2.1 i + s.2.2.1 i - s.2.2.1 0

def readMiddle (r : ℕ) (s : MiddleSample) : Middle → ℝ
  | .gainZero => s.2.2.1 0
  | .gainPlus => s.2.2.1 r
  | .gainMinus => s.2.2.1 (-(r : ℤ))
  | .gainTwo => s.2.2.2
  | .walkPlus => s.2.1 r
  | .walkMinus => s.2.1 (-(r : ℤ))
  | .loss => s.2.2.2 - s.2.2.1 0 - Offers.best r s.1 (profile s)

def readFresh (r : ℕ) (s : FreshSample) : Fresh → ℝ
  | .gain => s.2.2
  | .walkPlus => s.2.1 r
  | .walkMinus => s.2.1 (-(r : ℤ))
  | .loss => s.2.2 - Offers.best r s.1 s.2.1

/-- Only the second row and its input must be independent in each sample. -/
def Split (M : Measure MiddleSample) (F : Measure FreshSample) (ρ : Measure Offers.Row)
    (μ ν : Gaussian.Law) : Prop :=
  M.map (fun s => s.2.1) = ν ∧
  M.map (fun s => (s.1, profile s)) = ρ.prod μ ∧
  F.map (fun s => (s.1, s.2.1)) = ρ.prod ν

def middleLaw (B : ℝ) (r : ℕ) (M : Measure MiddleSample) : Measure Three.Point :=
  (M.map (readMiddle r)).map (middle B)

def freshLaw (B : ℝ) (r : ℕ) (F : Measure FreshSample) : Measure Three.Point :=
  (F.map (readFresh r)).map (fresh B)

end Triple

/-- At a single time the two constructions agree for every radius and scale. -/
def TripleIdentification : Prop :=
  ∀ (M : Measure Triple.MiddleSample) (F : Measure Triple.FreshSample)
    [IsProbabilityMeasure M] [IsProbabilityMeasure F]
    (ρ : Measure Offers.Row) [IsProbabilityMeasure ρ]
    (μ ν : Gaussian.Law) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
    Offers.Pinned ν → Triple.Split M F ρ μ ν →
    Offers.Pinned μ ∧ ∀ (B : ℝ) (r : ℕ),
      Triple.middleLaw B r M = (ρ.prod μ).map (Offers.triple B r) ∧
      Triple.freshLaw B r F = (ρ.prod ν).map (Offers.triple B r)

/-- Conditional assembly through DoubleMoments. The same two laws and
the same radius are used for the moments, the offers and the conclusion. -/
def TripleAssembly : Prop :=
  ∀ (b : ℕ → ℝ) (d d₀ ε e : ℝ) (D : ℝ≥0), Doubling.Scale b →
    0 < ε → ε < d₀ → d₀ < d → 5 * ε < e → 0 < D →
    ∀ (σ ν : Gaussian.Law) [IsProbabilityMeasure σ] [IsProbabilityMeasure ν]
      (μ : ℕ → Gaussian.Law) [∀ n, IsProbabilityMeasure (μ n)]
      (α : ℕ → Measure Offers.Rows) [∀ n, IsProbabilityMeasure (α n)]
      (ρ : ℕ → Measure Offers.Row) [∀ n, IsProbabilityMeasure (ρ n)]
      (M : ℕ → Measure Triple.MiddleSample) [∀ n, IsProbabilityMeasure (M n)]
      (F : ℕ → Measure Triple.FreshSample) [∀ n, IsProbabilityMeasure (F n)],
    let r := Doubling.radius b ε
    let ω := fun n => (M n).map (Triple.readMiddle (r n))
    let ω' := fun n => (F n).map (Triple.readFresh (r n))
    let P := fun n => Triple.middleLaw (b n) (r n) (M n)
    let Q := fun n => Triple.freshLaw (b n) (r n) (F n)
    Gaussian.Walk ν D → Offers.Pinned σ → Offers.Compare b d e (fun _ => σ) ν →
    Offers.First b d₀ e α σ (fun _ => σ) → Offers.First b d₀ e α ν μ →
    (∀ᶠ n : ℕ in atTop, Triple.Split (M n) (F n) (ρ n) (μ n) ν ∧
      ∀ᵐ a ∂ρ n, (Offers.sites (r n) a).Nonempty) →
    Triple.Gains ω ω' b → Triple.Endpoints ω ω' r → Triple.Losses ω ω' →
    (∀ n, IsProbabilityMeasure (P n)) ∧ (∀ n, IsProbabilityMeasure (Q n)) ∧
      Doubling.Compared P Q ε e

end TetrominoDeposition.Endgame
