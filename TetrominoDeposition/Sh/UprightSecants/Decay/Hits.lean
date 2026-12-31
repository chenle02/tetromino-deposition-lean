/-
Le Chen. T:sh-order, I4b, following SQ1 Q5d part (a), Hits of
Sh/UprightSecants/Decay/PartsTarget.lean, from the continuity of the flat deviation. Book,
Chapter 20; the continuity is the sentence at (finite search, no fixed atoms, E:sh-scales-6).
Adapted from Sh/Decay/Hits.lean for the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightSecants.Decay.HitsCore
public import TetrominoDeposition.Sh.UprightSecants.Decay.FromParts

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh.UprightSecants.Decay

open Graphical

universe u

/-- Continuity of t ↦ L_t at real ages at least one, for every clock space. Named input of part
(a); Chapter 20. -/
def MadContinuous : Prop :=
  Inputs.{u} → ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N → ContinuousOn (fun t : Time => Upright.Growth.mad P N t 0) (Ici 1)

/-- **Part (a) from the continuity of the flat deviation.** -/
theorem hits_of_continuous : MadContinuous.{u} → Hits.{u} := by
  intro hmc hin g L ν cap B h hS hnot
  obtain ⟨hlaws, -, -, -, hcap, τ, C, c, ζ, hC, -, hζ, hE, hR, -, -⟩ := hS
  obtain ⟨Ω, _, P, hP, N, hN⟩ := clocks_exist.{u}
  have eL : (fun t : Time => Upright.Growth.mad P N t 0) = L := funext (hlaws Ω P N hN).2
  have hcont : ContinuousOn L (Ici 1) := eL ▸ hmc hin Ω P N hN
  obtain ⟨c₀, hc₀, hdv⟩ := hin.2
  have hlow : ∀ T : Time, 1 ≤ T →
      c₀ * ((T : ℝ) / Real.log (2 + T)) ^ (1 / 4 : ℝ) ≤ 1 + L T := fun T hT => by
    have := hdv Ω P N hN T hT
    rwa [(hlaws Ω P N hN).2 T] at this
  exact hits_core hcap.2 hC hζ hc₀ hE hR hcont hlow hnot

end TetrominoDeposition.Sh.UprightSecants.Decay
