/-
Le Chen. Statements only: the inputs of `UniformGoodChange`. The rate of a fast path, L:mix-rate,
and one fast return with two exclusions, L:mix-n-f08, both with constants before the fraction. Book,
Chapter 19. `UniformReturn` is false as it stands and serves none of the 30 claims.
`UniformReturnEvery` in Mix/ReturnEveryTarget replaces it and gives the reason. -/
module

public import TetrominoDeposition.Mix.GoodChangeTarget

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace TetrominoDeposition.Mix

open Graphical (Counts Time)
open Ages (Diagram)

/-- The chance that the flat score of m units of sticky time is at least (g+b) m. -/
def gainChance {S : Type*} [MeasurableSpace S] (X : Diagram S) (b : ℝ) (m : ℕ) : ℝ :=
  X.law.real {ω | (X.speed 0 + b) * m ≤ X.score 0 m 0 0 ω}

/-- The cost of that gain per unit of time. -/
def gainCost {S : Type*} [MeasurableSpace S] (X : Diagram S) (b : ℝ) (m : ℕ) : ℝ :=
  -Real.log (gainChance X b m) / m

/-- The rate I(b) of the book: the least cost over the integer durations m ≥ 1. -/
def stickyRate {S : Type*} [MeasurableSpace S] (X : Diagram S) (b : ℝ) : ℝ :=
  ⨅ m : ℕ, gainCost X b (m+1)

/-- L:mix-rate, with (E:mix-24). The power σ and the constants a, C and y₀ come before the fraction.
The rate is the limit of the costs, vanishes at zero, is nondecreasing and convex, and lies between
a b² and C b^(1+σ). Every small y has a gain b in [y⁴,y] at which twice the gain costs at most eight
times as much. -/
def UniformStickyRate.{v} : Prop :=
  ∃ σ a C y₀ : ℝ, 0 < σ ∧ σ < 1 ∧ 0 < a ∧ 0 < C ∧ 0 < y₀ ∧ y₀ ≤ 1/2 ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S),
      (∀ b : ℝ, 0 < b → (∀ m : ℕ, 1 ≤ m → 0 < gainChance X b m) ∧
        Tendsto (gainCost X b) atTop (𝓝 (stickyRate X b))) ∧
      stickyRate X 0 = 0 ∧ MonotoneOn (stickyRate X) (Ici 0) ∧
      ConvexOn ℝ (Ici 0) (stickyRate X) ∧
      (∀ b : ℝ, 0 < b → b ≤ 1 → a * b^2 ≤ stickyRate X b ∧ stickyRate X b ≤ C * b^(1+σ)) ∧
      ∀ y : ℝ, 0 < y → y ≤ y₀ →
        ∃ b : ℝ, y^4 ≤ b ∧ b ≤ y ∧ stickyRate X (2*b) ≤ 8 * stickyRate X b

/-- The joint law of the sticky clocks and the noise. -/
def fieldLaw {S : Type*} [MeasurableSpace S] (X : Diagram S) : Measure (Counts × Noise) :=
  X.law.map fun ω => (eClocks X ω, sNoise X ω)

/-- What the field p shows in the box (s,s+l] at the sites within R of x₀. -/
def fieldBox (x₀ : ℤ) (R : ℝ) (s l : Time) (p : Counts × Noise) :
    closeSites x₀ R → Time → ℕ × ℝ :=
  boxInput Prod.fst Prod.snd (closeSites x₀ R) s (s + l) p

/-- L:mix-n-f08 for one field. At a gain b where twice the gain costs at most eight times as much
there are a width w and a unit of length l₀, both at most C b^(-6). At every multiple l of l₀ with
l ≥ C b^(-6), every slab and every centre there are two tests. The first reads the sites within w,
has chance at least exp(-1.1 l I(b)) and gives the path that returns with the gain b l. The second
reads the sites within B l and has chance at most 3 exp(-1.75 l I(b)), once for each exclusion and
once for a path that leaves the region. When it does not occur, both exclusions of `GoodChange`
hold, at 3 b l for one piece and at 0.995 b l for two pieces without a common point. -/
def UniformReturn.{v} : Prop :=
  ∃ C B : ℝ, 1 ≤ C ∧ 1 ≤ B ∧ ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (b : ℝ),
    0 < b → b ≤ 1/2 → stickyRate X (2*b) ≤ 8 * stickyRate X b →
      ∃ w l₀ : ℕ, 1 ≤ w ∧ 1 ≤ l₀ ∧ (w:ℝ) ≤ C * b^(-6:ℝ) ∧ (l₀:ℝ) ≤ C * b^(-6:ℝ) ∧
        ∀ m : ℕ, C * b^(-6:ℝ) ≤ ((m * l₀ : ℕ) : ℝ) → ∀ (s : Time) (x₀ : ℤ),
          let l : Time := ((m * l₀ : ℕ) : Time)
          let g : ℝ := X.speed 0
          ∃ (F₁ : Set (closeSites x₀ w → Time → ℕ × ℝ))
            (F₂ : Set (closeSites x₀ (B * l) → Time → ℕ × ℝ)), MeasurableSet F₁ ∧ MeasurableSet F₂ ∧
            Real.exp (-(1.1 * l * stickyRate X b)) ≤
              (fieldLaw X).real {p | fieldBox x₀ w s l p ∈ F₁} ∧
            (fieldLaw X).real {p | fieldBox x₀ (B * l) s l p ∈ F₂} ≤
              3 * Real.exp (-(1.75 * l * stickyRate X b)) ∧
            ∀ᵐ p ∂fieldLaw X,
              (fieldBox x₀ w s l p ∈ F₁ → ∃ (c : List ℤ) (q : ℝ),
                NoiseRoute X.d p.1 p.2 s true (s + l) x₀ c x₀ q ∧ g * l + b * l ≤ q) ∧
              (fieldBox x₀ (B * l) s l p ∉ F₂ →
                (∀ s' e t x c y q, ¬ HighPiece X.d p.1 p.2 s (s + l) x₀ w g (3 * (b * l))
                  s' e t x c y q) ∧
                ∀ s₁ e₁ t₁ x₁ c₁ y₁ q₁ s₂ e₂ t₂ x₂ c₂ y₂ q₂,
                  HighPiece X.d p.1 p.2 s (s + l) x₀ w g (0.995 * (b * l)) s₁ e₁ t₁ x₁ c₁ y₁ q₁ →
                  HighPiece X.d p.1 p.2 s (s + l) x₀ w g (0.995 * (b * l)) s₂ e₂ t₂ x₂ c₂ y₂ q₂ →
                    ∃ v z, Visits X.d p.1 p.2 s₁ e₁ t₁ x₁ c₁ y₁ q₁ v z ∧
                      Visits X.d p.1 p.2 s₂ e₂ t₂ x₂ c₂ y₂ q₂ v z)

/-- The supply of good changes from the rate and the estimates for one field. Its proof fixes the
old clocks outside the box (Fubini and Markov) and chooses b, l and W. -/
def GoodChangeSupply.{v} : Prop :=
  UniformStickyRate.{v} → UniformReturn.{v} → UniformGoodChange.{v}

end TetrominoDeposition.Mix
