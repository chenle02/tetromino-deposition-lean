/-
Le Chen. T:sh-order, I13 R1. L:sh-i13. Realize the frequency law and the full-measure
IV.2 path event on four films. Adapted from UprightRefillProofFilms and FilmTests. No
measurability of G in record space is required. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightPositiveCutsProofProjection
public import TetrominoDeposition.Cell.Bits
public import TetrominoDeposition.Ring.Join.Coins
public import TetrominoDeposition.Cell.FilmModel
public import TetrominoDeposition.Exchange.OptionsFilmPremise
public import TetrominoDeposition.Exchange.OptionsFilmSwap
public import TetrominoDeposition.Exchange.FilmShift
public import TetrominoDeposition.Shells.AxisShift.Closure

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Classical NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.Refill.First.Films

open Graphical (Time Counts Clocks good)
open Shells Cuts
open Shells.Variables (Scales radius)
open Exchange (Cut cuts bulk sixOptions)
open Anchor (pre post)
universe u v
open Cell (AxisZ Copies RecordZ Catalogue)
open Cell.Chord (Film frames flags tape filmSpace emptyFilm tape_meas)
open Exchange (half axes readTape readTape_meas)
open Shells.Variables (Readers sampled)
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {μ : Measure Film} [IsProbabilityMeasure μ]

abbrev Pair := Film × Film

def read : Pair → AxisZ := Prod.map half half

def law (μ : Measure Film) := (μ.map half).prod (μ.map half)

lemma read_law (hm : MarkedClocks 1 μ frames flags) :
    MeasurePreserving read (μ.prod μ) (law μ) := Exchange.sample_law hm

lemma film_regular (hm : MarkedClocks 1 μ frames flags) :
    ∀ᵐ f ∂μ, good (frames f) ∧ flags f = full := by
  filter_upwards [(Graphical.depth_and_good hm.1).2,(Cell.endpoints hm).2 rfl] with f hf he
  exact ⟨hf,funext he⟩

lemma records (hm : MarkedClocks 1 μ frames flags) (hc : Clocks P N) :
    P.map (Cell.stored N (fun _ => full)) = μ.map half :=
  Exchange.half_law (Mix.ZeroTails.all_sticky hc) hm

lemma four_law (hm : MarkedClocks 1 μ frames flags) :
    MeasurePreserving axes ((μ.prod μ).prod (μ.prod μ)) ((law μ).prod (law μ)) :=
  (read_law hm).prod (read_law hm)

lemma tests {B : ℝ → ℝ} {U : Variables.Readers} {G : ℝ → Set Copies} {θ d e : ℝ}
    (hm : MarkedClocks 1 μ frames flags) (hl : Swaps.Laws.{u} B U G θ d e) :
    Variables.Frequency ((law μ).prod (law μ)) U θ d e ∧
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
  obtain ⟨-,-,-,-,hfreq,ha⟩ := hl _ Q _ hc
  rw [records hm hc] at hfreq
  refine ⟨hfreq,?_⟩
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

end TetrominoDeposition.Sh.Upright.Refill.First.Films
