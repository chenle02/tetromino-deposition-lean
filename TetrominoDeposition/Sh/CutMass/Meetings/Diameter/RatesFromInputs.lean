/- Le Chen. IV.3(1). Uniform free rates for the exchange and refill. Book, Chapters 16 and
20. -/
module

public import TetrominoDeposition.Sh.CutMass.Meetings.Diameter.Rate.Single
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh.Ramp

open Graphical Shells Anchor Cuts.Parts.Supply Cuts.Parts.Supply.Meetings
open Shells.Diameter Mix.Shell

universe u

/-- Choose both constants on the same representative of the clock law.
Pull back a measurable envelope for each event separately. -/
theorem ratesFromInputs : RatesFromInputs.{u} := by
  intro tails gain costs motion g S hg hs
  obtain ⟨d,hd⟩ := exists_between (lt_min hs.a_pos (show (0:ℝ) < 1/4 by norm_num))
  have hκ : (1/4 : ℝ) ∈ Ioo 0 (1/2) := by constructor <;> norm_num
  let δ := (1/4 : ℝ)*meshExponent S d
  refine ⟨δ,mul_pos hκ.1 (mesh_pos hs hd).1,?_⟩
  by_cases h : Nonempty (Ages.Diagram ClockSpace.{u})
  · obtain ⟨X⟩ := h
    let Y := onClocks (Free.diagram X.clocks.1)
    obtain ⟨C,T₀,hC,ht,hb⟩ := Rate.single_law tails gain costs motion hg hs
      (show (1:ℝ) ≤ 2 by norm_num) hκ hd Y.clocks.1
    refine ⟨C,T₀,hC,ht,?_⟩
    intro T hT Ω _ P _ N hn A hA
    have hA' : ∀ i, |(A.site i : ℝ)| ≤ (T:ℝ)^(2:ℝ) := by
      intro i
      rw [Real.rpow_two]
      exact hA i
    have hboth := hb T hT A hA'
    rw [show (1:ℝ) - 1/4 = 3/4 by norm_num] at hboth
    let b := S.B ((T:ℝ)^(3/4:ℝ))
    constructor
    · intro y
      exact (Free.transfer X.clocks.1 hn
        {m | Vacancy.maximum m T A ∈ Icc y (y+b)}).trans (hboth.1 y)
    · exact (Free.transfer X.clocks.1 hn
        (Rate.separated T A b ((T:ℝ)^(-δ)*S.W T))).trans hboth.2
  · refine ⟨1,1,zero_lt_one,le_rfl,?_⟩
    intro T hT Ω _ P _ N hn
    exact (h ⟨onClocks (Free.diagram hn)⟩).elim

theorem freeRates (tails : AnchorInverseScale.{u}) (gain : ConfinedGain.{u})
    (costs : AnchorSlabCosts.{u}) (motion : FreeMotion.{u}) : FreeRates.{u} :=
  ratesFromInputs tails gain costs motion

end TetrominoDeposition.Sh.Ramp
