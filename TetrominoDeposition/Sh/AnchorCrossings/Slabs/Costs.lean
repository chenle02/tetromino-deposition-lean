/-
Le Chen. III.3 with the same constants for every clock space. Book, Chapter 20. The
single-record argument adapts Shells.GainLaw.stored_law to two spaces.
-/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.CostsTarget
import TetrominoDeposition.Sh.AnchorCrossings.Slabs.Closure
import TetrominoDeposition.Cell.Bits
import TetrominoDeposition.Cell.Translations

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
namespace TetrominoDeposition.Sh
open Graphical Shells Crossing

universe u

/-- Transfer a measurable test on two independent stored records.
The time and space quantifiers internal to the test stay together. -/
lemma Crossing.Slab.sameFailure {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {N : Ω → Counts} {N' : Ω' → Counts} (hn : Clocks P N) (hn' : Clocks P' N')
    {E : Set Cell.AxisZ} (he : MeasurableSet E) :
    let f := Cell.stored N (fun _ => full)
    let f' := Cell.stored N' (fun _ => full)
    (P.prod P).real {w | Prod.map f f w ∉ E} =
      (P'.prod P').real {w | Prod.map f' f' w ∉ E} := by
  intro f f'
  have h : MarkedClocks 1 P N (fun _ => full) := Mix.plain_clocks hn
  have h' : MarkedClocks 1 P' N' (fun _ => full) := Mix.plain_clocks hn'
  have hf : Measurable f := Cell.stored_meas h
  have hf' : Measurable f' := Cell.stored_meas h'
  have hm : Measurable (fun p : Counts × Cell.Bits => Cell.fieldOf p.1 p.2) :=
    Measurable.of_eval fun p => ((Cell.stream_measurable p.2).eval (a := p.1))
  have heq : P.map f = P'.map f' :=
    ((Cell.input_law h h').comp (Cell.store_meas.comp hm)).map_eq
  have hpair : (P.prod P).map (Prod.map f f) = (P'.prod P').map (Prod.map f' f') := by
    rw [← Measure.map_prod_map P P hf hf, ← Measure.map_prod_map P' P' hf' hf', heq]
  have e := congrArg (fun μ : Measure Cell.AxisZ => μ Eᶜ) hpair
  simp only [Measure.map_apply (hf.prodMap hf) he.compl,
    Measure.map_apply (hf'.prodMap hf') he.compl] at e
  exact congrArg ENNReal.toReal e

/-- Choose the multiplier, shape, constant and power on a single reference
space. Only the final measurable event is carried to the requested space. -/
theorem anchorSlabCosts : Slab.CostsFromInputs.{u} := by
  intro hj ht hu g S hg hS
  obtain ⟨Ω, _, P, _, N, _, hm⟩ := Cell.bits_exist.{u} 1
  have hn : Clocks P N := hm.1
  have h := anchorStanding hg hS hn
  have hs : MarkedClocks 1 P N (fun _ => full) := Mix.plain_clocks hn
  let f := Cell.stored N (fun _ => full)
  have reg : ∀ᵐ w ∂P.prod P, RegularAxis (Prod.map f f w) := by
    filter_upwards [AxisShift.quiet_pair hs 0] with w hw
    exact hw.1
  obtain ⟨B₀, hB₀, hcost⟩ := Slab.all_costs h reg (hj g S hg hS Ω P N hn)
    (ht g S hg hS Ω P N hn) (hu g S hg hS Ω P N hn)
  refine ⟨h.even, B₀, hB₀, fun ε hε => ?_⟩
  obtain ⟨F, C, k, hF, hC, hk, slab⟩ := hcost ε hε
  refine ⟨F, C, k, hF, hC, hk, fun T hT a y u hu => ?_⟩
  obtain ⟨E, he, hloc, hp, hok⟩ := slab T hT a y u hu
  intro Ω' _ P' _ N' hn'
  exact ⟨E, he, hloc, (Slab.sameFailure hn' hn he).trans_le hp,
    fun X hX _ hE => hok X hX hE⟩

end TetrominoDeposition.Sh
