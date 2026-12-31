/- Le Chen. IV.3. Uniformity via the common law of regular square clocks. Book, Chapters 16
and 20. -/
module

public import TetrominoDeposition.Sh.CutMass.Meetings.Diameter.Free.Sample
public import TetrominoDeposition.Sh.AnchorLawsProof
public import TetrominoDeposition.Mix.Shell.Clocks
public import TetrominoDeposition.Mix.Frac.ScoreLimit

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Free

open Graphical Shells Anchor
open Shells.Variables (Scales)
open Shells.Diameter

universe u

open Mix.Shell

variable {Ω Ω' : Type u} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts}
  {P' : Measure Ω'} [IsProbabilityMeasure P'] {N' : Ω' → Counts}

def diagram (h : Clocks P N) : Ages.Diagram Ω :=
  ⟨1,zero_lt_one,P,inferInstance,N,fun _ => full,Anchor.full_marked h⟩

lemma same (h : Clocks P N) (h' : Clocks P' N') :
    P.map (toClock (diagram h)) = P'.map (toClock (diagram h')) := by
  apply clock_ext
  have hr : Measurable fun c : ClockSpace.{u} => c.down.1 :=
    measurable_subtypeVal.comp measurable_down
  rw [Measure.map_map hr (toClock_meas _),Measure.map_map hr (toClock_meas _)]
  refine (Measure.map_congr (toClock_eq (diagram h))).trans
    (Eq.trans ?_ (Measure.map_congr (toClock_eq (diagram h'))).symm)
  have he := Mix.Frac.clock_law h h'
  let f : Counts → Counts × Cell.Bits := fun n => (n, full)
  have hf : Measurable f := measurable_id.prodMk measurable_const
  change P.map (f ∘ N) = P'.map (f ∘ N')
  rw [← Measure.map_map hf h.1,← Measure.map_map hf h'.1,he]

/-- Constants may be obtained on a single canonical sample. No measurability
assumption on the failure predicate is required to pull an upper bound back. -/
lemma transfer (h : Clocks P N) (h' : Clocks P' N') (B : Set Counts) :
    P'.real {ω | N' ω ∈ B} ≤
      (onClocks (diagram h)).law.real {c | (onClocks (diagram h)).N c ∈ B} := by
  let Y := onClocks (diagram h)
  let U := {c | Y.N c ∈ B}
  have hm : MeasurePreserving (toClock (diagram h')) P' Y.law :=
    ⟨toClock_meas _,(same h h').symm⟩
  change _ ≤ Y.law.real U
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  rw [← measure_toMeasurable U,← hm.measure_preimage
    (measurableSet_toMeasurable _ _).nullMeasurableSet]
  apply measure_mono_ae
  filter_upwards [toClock_eq (diagram h')] with ω hω hb
  apply subset_toMeasurable Y.law U
  change (toClock (diagram h') ω).down.1.1 ∈ B
  rw [hω]
  exact hb

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Free
