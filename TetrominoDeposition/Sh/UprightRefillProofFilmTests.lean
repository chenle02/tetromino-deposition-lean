/-
Le Chen. T:sh-order, I13 R2. L:sh-i13. Read local tests and the common path event on a
fixed law of four films. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofFilms
public import TetrominoDeposition.Exchange.OptionsFilmPremise

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function ProbabilityTheory
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill.Films

open Graphical Shells Anchor Exchange Cuts CuttingPlanarity
open Shells.Variables (Scales radius)
universe u v
open Cell (AxisZ Copies RecordZ)
open Cell.Chord (Film frames flags)
open Exchange.Moments (Rel)
open Shells.Variables (Readers sampled)
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {μ : Measure Film} [IsProbabilityMeasure μ]

lemma records (hm : MarkedClocks 1 μ frames flags) (hc : Clocks P N) :
    P.map (Cell.stored N (fun _ => full)) = μ.map half :=
  Exchange.half_law (Mix.ZeroTails.all_sticky hc) hm

lemma four_law (hm : MarkedClocks 1 μ frames flags) :
    MeasurePreserving axes ((μ.prod μ).prod (μ.prod μ)) ((law μ).prod (law μ)) :=
  (read_law hm).prod (read_law hm)

lemma prob (hm : MarkedClocks 1 μ frames flags) : IsProbabilityMeasure (law μ) :=
  by
    rw [← (read_law hm).map_eq]
    exact (Measure.isProbabilityMeasure_map_iff (read_law hm).measurable.aemeasurable).mpr inferInstance

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 600000 in
/-- The common full event is asserted on clock samples. Pull it through a universe
lift of the films without assigning it measurability on integer records. -/
lemma tests {B : ℝ → ℝ} {U : Variables.Readers} {G : ℝ → Set Copies} {θ d e : ℝ}
    (hm : MarkedClocks 1 μ frames flags) (hl : Swaps.Laws.{u} B U G θ d e) :
    Variables.LocalTests B ((law μ).prod (law μ)) U ∧
      Variables.Exponential ((law μ).prod (law μ)) U ∧
      ∀ᵐ w ∂(μ.prod μ).prod (μ.prod μ), axes w ∈ G 1 := by
  let Q := μ.map (ULift.up.{u} : Film → _)
  have hup : MeasurePreserving (ULift.up.{u} : Film → _) μ Q := ⟨measurable_up,rfl⟩
  have : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff measurable_up.aemeasurable).mpr inferInstance
  have hdown : MeasurePreserving (ULift.down.{u} : _ → Film) Q μ := by
    refine ⟨measurable_down,?_⟩
    unfold Q
    rw [Measure.map_map measurable_down measurable_up]
    exact Measure.map_id
  have hc := (Ring.Join.pull_marked hm hdown).1
  obtain ⟨-,hloc,hex,-,-,ha⟩ := hl _ Q _ hc
  rw [records hm hc] at hloc hex
  refine ⟨hloc,hex,?_⟩
  have hpair : ∀ᵐ p ∂μ.prod μ, flags p.1 = full ∧ flags p.2 = full := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (film_regular hm),
      Measure.quasiMeasurePreserving_snd.ae (film_regular hm)] with p h1 h2
    exact ⟨h1.2,h2.2⟩
  have hp := hup.prod hup
  filter_upwards [(hp.prod hp).quasiMeasurePreserving.ae (ha 1 le_rfl),
    Measure.quasiMeasurePreserving_fst.ae hpair,Measure.quasiMeasurePreserving_snd.ae hpair]
      with w hw h1 h2
  simpa only [axes, sampled, Prod.map, half, Cell.stored, Cell.clocksOf,
    comp_apply, ULift.down_up, h1.1, h1.2, h2.1, h2.2] using hw

lemma unshift (hm : MarkedClocks 1 μ frames flags) (s : ℝ) (z : ℤ) :
    ∀ᵐ p ∂μ.prod μ, ∃ n, good n ∧ Sees s z n (read p) := by
  obtain ⟨f,hf,ht⟩ := change hm (-s) (-z)
  filter_upwards [ht,hf.quasiMeasurePreserving.ae
    (Measure.quasiMeasurePreserving_snd.ae (film_regular hm))] with p hp hg
  refine ⟨_,hg.1,fun t ht i e => ?_⟩
  have h := hp.symm t i e
  rw [neg_neg,neg_neg] at h
  exact h.trans (read_past (p := f p) hg.2 ht _ _)

end TetrominoDeposition.Sh.Upright.Refill.Films
