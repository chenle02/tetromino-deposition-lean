/-
Le Chen. Oscillation on a whole spatial interval from the flat moments of V1. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Duration.GradientIncrement
public import TetrominoDeposition.Cell.ShortfallSupplyMoment

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory

namespace TetrominoDeposition.Sh.Duration

open Graphical

universe u

variable {K : ℝ → ℝ}

lemma flat_spatial (hK : ∀ q : ℝ, 1 ≤ q → 0 < K q) (h : AnchorFlatMoments.{u} K)
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (hN : Clocks P N) (t : Time) (ht : 0 < t) :
    Cell.SpatialMoments P (fun ω i => anchorScore N t 0 i ω)
      (fun p : ℕ => (K p) ^ (p:ℝ)) := by
  intro p hp y m hm
  have hp' : 1 ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
  exact (increment_moment hK h hN t ht p hp' y m hm).2

/-- One fourth-moment constant for all positive ages, centers and
clock spaces. The two definitions of oscillation agree by reduction. -/
lemma flat_osc_four (hK : ∀ q : ℝ, 1 ≤ q → 0 < K q) (h : AnchorFlatMoments.{u} K) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ t : Time, 0 < t →
      ∀ n : ℕ, 1 ≤ n → ∀ y : ℤ,
        let U := fun ω => Cell.shortOsc n y (fun i => anchorScore N t 0 i ω)
        Integrable (fun ω => U ω ^ 4) P ∧ (∫ ω, U ω ^ 4 ∂P) ≤ C * (n:ℝ)^2 := by
  obtain ⟨C,hC,hb⟩ := (Cell.spatialOscillation.{u}).1
    (fun p : ℕ => (K p) ^ (p:ℝ)) 4 (by norm_num)
  refine ⟨C,hC,?_⟩
  intro Ω _ P _ N hN t ht n hn y
  exact Cell.ShortfallSupply.fourth (hb Ω P _ (flat_spatial hK h hN t ht) n hn y)

end TetrominoDeposition.Sh.Duration
