/-
Le Chen. Statement only: the supply of the good new clocks of unit B1.
Book, Chapter 19, L:mix-n-f08 (one fast return and two exclusions) with the rate of
L:mix-rate, in the form that L:mix-a19 uses after its tests: given the old clocks outside the
box, the new clocks in the box succeed with chance at least exp(-1.2 l I(b)).
-/
module

public import TetrominoDeposition.Mix.SlabStepTarget
public import TetrominoDeposition.Mix.CutSwapTarget
public import TetrominoDeposition.Mix.SetGainTarget

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix

open Graphical (Time)
open Ages (Diagram)

/-- The clocks and the noise of ω, with the box (a,b] at the sites within W of x₀ taken from ω',
are a good change with the gain β: a path from x₀ back to x₀ earns β above the speed, no piece
earns 3 β, and two pieces that earn 0.995 β each have a common point. -/
def ChangeWorks {S : Type*} [MeasurableSpace S] (X : Diagram S) (a b : Time) (x₀ : ℤ) (W β : ℝ)
    (ω ω' : S) : Prop :=
  GoodChange X.d (swapCounts (closeSites x₀ W) a b (eClocks X ω) (eClocks X ω'))
    (swapNoise (closeSites x₀ W) a b (sNoise X ω) (sNoise X ω')) a b x₀ W (X.speed 0) β (3*β)
    (0.995*β)

/-- **The supply of good changes.** For every large h there are a gain b, a length l and a
half-width W, in the ranges that the tests of the slab allow, such that at every slab of length l
and every centre the following holds. Outside an event G of the old clocks of chance at most
A exp(-a √h), read from the sites within B l of the centre during the slab, the new clocks work
with chance at least exp(-A h^(1-η)). The exponent of the loss, γ, may be taken as small as one
likes, and w₀ is any positive number. The constants depend on γ and w₀ only. The gain, the length
and the width may depend on the diagram and on h, but not on the slab or on the centre. -/
def UniformGoodChange.{v} : Prop :=
  ∃ γ₁ : ℝ, 0 < γ₁ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₁ → ∀ w₀ : ℝ, 0 < w₀ →
    ∃ η B A a H : ℝ, 0 < η ∧ η < 1 ∧ 1 ≤ B ∧ 1 ≤ A ∧ 0 < a ∧ 1 ≤ H ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (h : ℝ), H ≤ h →
        ∃ (b W : ℝ) (l : Time), h ^ (-γ) ≤ b ∧ b ≤ 1 ∧ 10^10 * h ≤ b * l ∧
          b * l ≤ 2 * 10^10 * h ∧ 0 ≤ W ∧ W + 1 ≤ w₀ * b * h ∧
          ∀ (s : Time) (x₀ : ℤ), ∃ G : Set (closeSites x₀ (B * l) → Time → ℕ × ℝ),
            MeasurableSet G ∧
            X.law.real {ω | boxInput (eClocks X) (sNoise X) (closeSites x₀ (B * l)) s (s + l) ω
              ∈ G} ≤ A * Real.exp (-a * √h) ∧
            ∀ᵐ ω ∂X.law,
              boxInput (eClocks X) (sNoise X) (closeSites x₀ (B * l)) s (s + l) ω ∉ G →
                ENNReal.ofReal (Real.exp (-A * h ^ (1 - η))) ≤
                  X.law {ω' | ChangeWorks X s (s + l) x₀ W (b * l) ω ω'}

end TetrominoDeposition.Mix
