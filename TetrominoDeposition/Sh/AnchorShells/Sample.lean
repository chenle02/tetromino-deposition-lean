/-
Le Chen. Square IV.2. Joint original-clock exception. Keep an independent positive half and a
partner axis until after the frequency estimate. Project by integrating out both auxiliary
variables at a fixed cut. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.AnchorShells.Silent
public import TetrominoDeposition.Sh.AnchorShells.Projection
public import TetrominoDeposition.Sh.AnchorShells.Transport
public import TetrominoDeposition.Sh.AnchorShells.Frequency

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Classical ENNReal

namespace TetrominoDeposition.Sh.AnchorShell

open Graphical Shells Exchange Cuts
open Shells.Variables (Clear pairLaw)
open Cell (AxisZ Copies)

variable {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
  {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts}

def sample (N : Ω → Counts) (d : Data) (z : Cut) (w : Ω × Ω × AxisZ) : Copies :=
  (scan (origin d z) z.2 (extend N (w.1,w.2.1)),w.2.2)

lemma sample_mp (h : Clocks P N) (d : Data) (z : Cut) :
    MeasurePreserving (sample N d z) (P.prod (P.prod (axisLaw P N))) (pairLaw (halfLaw P N)) := by
  have := axis_prob h
  exact ((((scan_mp h (origin d z) z.2).comp (extend_mp h)).prod
    (MeasurePreserving.id (axisLaw P N))).comp (measurePreserving_prodAssoc P P (axisLaw P N)).symm)

lemma sample_meas (h : Clocks P N) (d : Data) {z : Λ → Cut} {w : Λ → Ω × Ω × AxisZ}
    (hz : Measurable z) (hw : Measurable w) : Measurable fun u => sample N d (z u) (w u) :=
  (scan_meas.comp ((hz.fst.sub measurable_const).prodMk (hz.snd.prodMk
    ((extend_mp h).measurable.comp (hw.fst.prodMk hw.snd.fst))))).prodMk hw.snd.snd

/-- Outside F the original clocks have a representative on which
all the deterministic tests can be applied simultaneously. -/
theorem original_exception (h : Clocks P N) (d : Data)
    {G E : Set Copies} (hg : MeasurableSet G) (he : MeasurableSet E)
    (ha : ∀ᵐ z ∂pairLaw (halfLaw P N), z ∈ G) :
    ∃ F : Set (Cut × Ω), MeasurableSet F ∧
      (∀ z, P.real {ω | (z,ω) ∈ F} ≤ (pairLaw (halfLaw P N)).real E) ∧
      ∀ z ω, (z,ω) ∉ F → good (N ω) ∧
        ∃ w : Copies, View (origin d z) z.2 w.1 (N ω) ∧ RegularAxis w.1 ∧
          (∀ I, Clear I w.1) ∧ w ∈ G ∧ w ∉ E := by
  have := axis_prob h
  obtain ⟨A,hm,hfull,hs⟩ := clock_support h
  let Q := P.prod (axisLaw P N)
  let raw : (Cut × Ω) × Ω × AxisZ → Ω × Ω := fun u => (u.1.2,u.2.1)
  let t : (Cut × Ω) × Ω × AxisZ → ℝ := fun u => origin d u.1.1
  let read : (Cut × Ω) × Ω × AxisZ → Copies := fun u => sample N d u.1.1 (u.1.2,u.2)
  let D : Set ((Cut × Ω) × Ω × AxisZ) :=
    {u | raw u ∈ A ∧ silent (extend N (raw u)) (t u) ∧ read u ∈ G ∧ read u ∉ E}
  have hm' : Measurable raw := measurable_fst.snd.prodMk measurable_snd.fst
  have ht : Measurable t := measurable_fst.fst.fst.sub measurable_const
  have hr : Measurable read := sample_meas h d measurable_fst.fst
    (measurable_fst.snd.prodMk measurable_snd)
  have hd : MeasurableSet D := (hm' hm).inter
    ((silent_meas ((extend_mp h).measurable.comp hm') ht).inter ((hr hg).inter (hr he.compl)))
  refine ⟨unavoidable Q Dᶜ,unavoidable_meas Q hd.compl,?_,?_⟩
  · intro z
    let f : Ω × Ω × AxisZ → (Cut × Ω) × Ω × AxisZ := fun w => ((z,w.1),w.2)
    have hf : Measurable f := (measurable_const.prodMk measurable_fst).prodMk measurable_snd
    have hw : MeasurePreserving (fun w : Ω × Ω × AxisZ => (w.1,w.2.1))
        (P.prod Q) (P.prod P) :=
      measurePreserving_fst.comp (measurePreserving_prodAssoc P P (axisLaw P N)).symm
    have hx := sample_mp h d z
    change P.real (Prod.mk z ⁻¹' unavoidable Q Dᶜ) ≤ _
    rw [unavoidable_section]
    apply (unavoidable_measure P Q (hf hd.compl)).trans
    rw [measureReal_def,measureReal_def,← hx.measure_preimage he.nullMeasurableSet]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [hw.quasiMeasurePreserving.ae hfull,
      hw.quasiMeasurePreserving.ae (silent_ae h (origin d z)),
      hx.quasiMeasurePreserving.ae ha] with w hA hq hG
    exact fun hn => Classical.byContradiction fun hE => hn ⟨hA,hq,hG,hE⟩
  · intro z ω hω
    obtain ⟨y,hy⟩ := avoids hω
    obtain ⟨hA,hq,hG,hE⟩ := not_not.mp hy
    obtain ⟨hn,hX⟩ := hs (ω,y.1) hA
    obtain ⟨hv,hc⟩ := scan_clear (s := origin d z) hX hq z.2
    refine ⟨hn,sample N d z (ω,y),?_,scan_regular (origin d z) z.2 hX,hc,hG,hE⟩
    exact view_of_seen (w := (ω,y.1)) (N := N) hv

end TetrominoDeposition.Sh.AnchorShell
