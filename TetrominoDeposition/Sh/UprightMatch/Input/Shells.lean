/-
Le Chen. T:sh-order, I14c, the input of J2. The laws of the shell tests,
read on the two half axes of the clock space of the exchange.
-/
module

public import TetrominoDeposition.Sh.UprightShellsTarget
public import TetrominoDeposition.Sh.SquareMatch.Assembly.Lift
public import TetrominoDeposition.Sh.Swap.Density
public import TetrominoDeposition.Exchange.Radii.Halves

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Function Set
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.Upright.Matching.Build

open Shells Exchange Graphical
open Shells.Variables (Readers)
open Cell (Copies)
open SquareMatch.Build (Higher high countHigh up high_prob clocks)

universe u

variable {M : Swap.Space}

/-- The stored departures of the lifted clocks are those of the clocks. -/
lemma stored_high (hM : M.Law) : (high.{u} M).map (Cell.stored countHigh fun _ => full) =
    M.μ.map (Cell.stored Swap.counts fun _ => full) := by
  have := hM.1
  have hm : Measurable (Cell.stored Swap.counts fun _ : Clock => full) :=
    Cell.stored_meas (M.reads hM).clocks
  exact Measure.map_map (hm.comp measurable_down) measurable_up

theorem shells_at {W : ℝ → ℝ} {U : Readers} {G : ℝ → Set Copies} {σ d e : ℝ}
    (h : Swaps.Laws.{u} W U G σ d e) (hM : M.Law) :
    let Q := M.fresh.map values
    Variables.LocalTests W Q U ∧ Variables.Exponential Q U ∧ Variables.Rare Q U σ ∧
      Variables.Frequency Q U σ d e ∧
      ∀ D, 1 ≤ D → ∀ᵐ x ∂M.fresh, values x ∈ G D := by
  have := hM.1
  have := high_prob.{u} hM
  have R := M.reads hM
  obtain ⟨-,h1,h2,h3,h4,h5⟩ := h Higher.{u} (high M) countHigh (clocks hM)
  have hv : MeasurePreserving (Subtype.val : Clock → Cell.AxisZ) M.μ
      ((M.μ.map (Cell.stored Swap.counts fun _ => full)).prod
        (M.μ.map (Cell.stored Swap.counts fun _ => full))) := ⟨measurable_subtypeVal,R.law⟩
  have hp : IsProbabilityMeasure (M.μ.map (Cell.stored Swap.counts fun _ => full)) :=
    (Measure.isProbabilityMeasure_map_iff (Cell.stored_meas R.clocks).aemeasurable).mpr hM.1
  have e : M.fresh.map values = _ := (hv.prod hv).map_eq
  dsimp only
  rw [e,← stored_high.{u} hM]
  refine ⟨h1,h2,h3,h4,fun D hD => ?_⟩
  have u2 := (up.{u} M).prod (up.{u} M)
  exact Radii.halves_ae R ((u2.prod u2).quasiMeasurePreserving.ae (h5 D hD))

end TetrominoDeposition.Sh.Upright.Matching.Build
