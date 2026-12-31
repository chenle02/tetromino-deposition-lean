/-
Le Chen. Negative correlation with a decreasing event on a fixed exterior. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Selected.ExtraMono
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Variables (Scales)
open Diameter (slab)

open Cell (AxisZ Tag RecordZ ClockField storeField stored clocksOf insertAt)
open Graphical (Time Counts)
variable {n : ℕ} {D : Fin n → Finset ℤ} {a t L u : ℝ} {z : Tag}
  {X Y : AxisZ} {x y f : RecordZ} {Z : ClockField} {E B : Set AxisZ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {β : Ω → Cell.Bits} {α : unitInterval}

lemma fresh_mass (h : MarkedClocks α P N β) (hf : GoodHalf f) (hE : MeasurableSet E)
    (he : PositiveHalf E) :
    P.real {ω | (stored N β ω,f) ∈ E} =
      ((P.map (stored N β)).prod (P.map (stored N β))).real E := by
  have hm := Cell.stored_meas h
  have hg : MeasurePreserving (stored N β) P (P.map (stored N β)) := ⟨hm,rfl⟩
  have hh : MeasurableSet {ω | (stored N β ω,f) ∈ E} := hE.preimage (hm.prodMk (measurable_const (a := f)))
  unfold Measure.real
  rw [← (hg.prod hg).measure_preimage hE.nullMeasurableSet,
      ← (measurePreserving_fst (μ := P) (ν := P)).measure_preimage hh.nullMeasurableSet]
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (good_half_ae h),
    Measure.quasiMeasurePreserving_snd.ae (good_half_ae h)] with w hw hk
  exact he _ _ _ hw hf hk

lemma fresh_negative {A C : Set ClockField} (h : MarkedClocks α P N β)
    (ha : MeasurableSet A) (hc : MeasurableSet C)
    (hu : Cell.MonotoneByInsertion P α (clocksOf N β) true Aᶜ)
    (hv : Cell.MonotoneByInsertion P α (clocksOf N β) true C) :
    let g := clocksOf N β
    P.real (g ⁻¹' (A ∩ C)) ≤ P.real (g ⁻¹' A) * P.real (g ⁻¹' C) := by
  dsimp only
  have hb := Cell.increasing_pair h hc ha.compl hv hu
  dsimp only at hb
  have hh := ha.preimage (Cell.clocks_meas h)
  rw [preimage_inter,preimage_compl,measureReal_compl hh,probReal_univ] at hb
  have hl := measureReal_inter_add_sdiff (μ := P) (s := clocksOf N β ⁻¹' C) hh
  rw [sdiff_eq,inter_comm (clocksOf N β ⁻¹' C) (clocksOf N β ⁻¹' A)] at hl
  rw [preimage_inter]
  linarith only [hl,hb]

lemma fresh_section (h : MarkedClocks α P N β) (hf : GoodHalf f) (ha : 0 ≤ a)
    (hL : 0 ≤ L) (hs : ∀ᵐ ω ∂P, SafePair x (stored N β ω))
    (hb : MeasurableSet B) (hd : Decreases a L D B)
    (hE : MeasurableSet E) (he : PositiveHalf E) (hr : Rises E) :
    let g := stored N β
    P.real {ω | ((swapBand a L D (x,g ω)).1,f) ∈ B ∧ (g ω,f) ∈ E} ≤
      P.real {ω | ((swapBand a L D (x,g ω)).1,f) ∈ B} * ((P.map g).prod (P.map g)).real E := by
  dsimp only
  rw [← fresh_mass h hf hE he]
  refine fresh_negative h ?_ ?_ (patched_down h hf ha hL hd hs) (fresh_up h hf hr)
  · exact hb.preimage ((measurable_fst.comp
      ((swapBand_meas a L D).comp (measurable_const.prodMk Cell.store_meas))).prodMk
        measurable_const)
  · exact hE.preimage (Cell.store_meas.prodMk measurable_const)

end TetrominoDeposition.Shells.Selected
