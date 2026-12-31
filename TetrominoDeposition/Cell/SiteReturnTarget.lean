/-
Le Chen. A fast path to a prescribed end, and the test of one slab start. Book, Chapter 15 (in
the proof of L:fixed-count). Statement only.
-/
module

public import TetrominoDeposition.Cell.SlabTarget

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Cell

open Graphical SpatialTest Slab Rate

universe u

namespace SiteReturn

/-- A path over the whole slab (s₀, s₀ + ℓ] from the output x at the top time to
z at the bottom, that stays within W of x and earns q. -/
def Reaches (n : Counts) (B : Bits) (s₀ ℓ : Time) (x z : ℤ) (W : ℝ) (q : ℤ) : Prop :=
  ∃ V : Set ℤ, Ring.Box.segment n B s₀ (Ioc s₀ (s₀ + ℓ)) x z q V ∧
    V ⊆ {y | |(y:ℝ) - x| ≤ W}

/-- On the fields of W there is a path from x to z earning (v + 0.97b)ℓ within w,
and no path from within w earns 3bℓ above speed. -/
def Wins (W : Set ClockField) (v : ℝ) (s₀ ℓ : Time) (x z : ℤ) (w b : ℝ) : Prop :=
  ∀ (n : Counts) (B : Bits), good n → Quiet n s₀ → fieldOf n B ∈ W →
    (∃ q : ℤ, Reaches n B s₀ ℓ x z w q ∧ (v + 0.97 * b) * ℓ ≤ q) ∧
    ¬ Return.Exceeds n B v s₀ ℓ x w (3 * b * ℓ)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The connections hold about x. For every end z within d of x, fresh clocks
within w of x put the field in W z with probability at least exp(−1.2 ℓ I(b)). -/
def Suitable (μ : Measure Ω) (N : Ω → Counts) (M : Ω → Bits) (I : ℝ → ℝ)
    (W : ℤ → Set ClockField) (v : ℝ) (s₀ ℓ : Time) (x : ℤ) (w : ℕ) (b C d : ℝ) (ω : Ω) : Prop :=
  ConnectedSlab (N ω) (M ω) v s₀ ℓ x (w+1) (b / (10^5 * (1+v))) C ∧
  ∀ z : ℤ, |(z:ℝ) - x| ≤ d → ENNReal.ofReal (Real.exp (-(1.2 * ℓ * I b))) ≤
    μ {ω' | BoxRedraw.redraw {y | |y - x| ≤ (w:ℤ)} s₀ (s₀ + ℓ)
      (fieldOf (N ω) (M ω)) (fieldOf (N ω') (M ω')) ∈ W z}

end SiteReturn

/-- The tests of one slab start x, with ends z within δℓ of x, δ = c₀ b³. The
constants c₀, E, C₃ come before the power ρ of h that bounds the gain from below.
One choice of b, w, ℓ serves every clock space, slab, start and end. The test U
is chosen before the end. Here w is the book's w'. -/
def SiteReturn (α : unitInterval) (I : ℝ → ℝ) : Prop :=
  ∃ c₀ E C₃ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < E ∧ 1 ≤ C₃ ∧
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1/4 → ∃ η : ℝ, 0 < η ∧ η < 1 ∧
    ∀ L : ℝ, 1 ≤ L → ∃ C H : ℝ, 1 ≤ C ∧ 1 ≤ H ∧ ∀ h : ℝ, H ≤ h →
    ∃ (b : ℝ) (w ℓ : ℕ), Lengths I ρ η L C h b w ℓ ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α μ N M →
      let v := velocity μ N (marks ∘ M) 0
      let δ := c₀ * b^3
      ∀ (s₀ : Time) (x : ℤ), ∃ (W : ℤ → Set ClockField) (U : Set ClockField),
        (∀ z : ℤ, |(z:ℝ) - x| ≤ δ * ℓ →
          IsLocal (box (s₀ + ℓ) ℓ x (C₃ * ℓ)) (W z) ∧ SiteReturn.Wins (W z) v s₀ ℓ x z w b) ∧
        IsLocal (box (s₀ + ℓ) ℓ x (C₃ * ℓ)) U ∧
        μ {ω | fieldOf (N ω) (M ω) ∈ U} ≤ ENNReal.ofReal (Real.exp (-(δ^E * ℓ))) ∧
        ∀ᵐ ω ∂μ, fieldOf (N ω) (M ω) ∉ U →
          SiteReturn.Suitable μ N M I W v s₀ ℓ x w b C₃ (δ * ℓ) ω

/-- The producer, with the inputs of `SlabReturnSupply`. -/
def SiteReturnSupply : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) → PowerConnection.{u} α →
    ∀ I : ℝ → ℝ, RateBasics.{u} α I →
      (∃ σ c C : ℝ, 0 < σ ∧ σ < 1 ∧ 0 < c ∧ 0 < C ∧ PowerBounds I σ c C) → Doubling I →
      PowerReturn.{u} α I → SiteReturn.{u} α I

end TetrominoDeposition.Cell
