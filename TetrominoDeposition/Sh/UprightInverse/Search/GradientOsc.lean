/-
Le Chen. T:sh-order, I9c. Uniform fourth moment of the spatial oscillation. Book, Chapter
20. Adapted from SQ1 Q11 Duration/GradientOsc.lean for the upright bar.
-/
module

public import TetrominoDeposition.Sh.UprightInverse.Search.GradientIncrement
public import TetrominoDeposition.Cell.ShortfallSupplyMoment

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory

namespace TetrominoDeposition.Sh.Upright.Inverse.Search

open Graphical

universe u

/-- One fourth-moment constant for all positive ages, centers and
clock spaces. The two definitions of oscillation agree by reduction. -/
lemma flat_osc_four (h : FlatMoments.{u}) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ t : Time, 0 < t →
      ∀ n : ℕ, 1 ≤ n → ∀ y : ℤ,
        let U := fun ω => Cell.shortOsc n y (fun i => field N t 0 i ω)
        Integrable (fun ω => U ω ^ 4) P ∧ (∫ ω, U ω ^ 4 ∂P) ≤ C * (n:ℝ)^2 := by
  choose! K hK using increment_moment h
  obtain ⟨C,hC,hb⟩ := (Cell.spatialOscillation.{u}).1
    (fun p : ℕ => K p) 4 (by norm_num)
  refine ⟨C,hC,?_⟩
  intro Ω _ P _ N hN t ht n hn y
  have hs : Cell.SpatialMoments P (fun ω i => field N t 0 i ω) (fun p : ℕ => K p) := by
    intro p hp z m hm
    have hp' : 1 ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
    exact hK p hp' Ω P N hN t ht z m hm
  exact Cell.ShortfallSupply.fourth (hb Ω P _ hs n hn y)

end TetrominoDeposition.Sh.Upright.Inverse.Search
