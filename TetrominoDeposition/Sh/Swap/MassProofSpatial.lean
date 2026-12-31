/- Le Chen. J3, Chapter 20. -/
module

public import TetrominoDeposition.Sh.Swap.MassProofSections

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Swap

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius side)

universe u

namespace Restore

variable {Ω : Type u} {d : Cuts.Data} {L : ℝ}

variable {ρ C H : ℝ} {E : Set Ω}

/-- At fixed clocks, the cut layer almost surely has no launch. Adapted from
CutMass/Integrals.fresh. -/
lemma fresh {m : Counts} (hm : good m) (d : Cuts.Data) :
    ∀ᵐ o ∂cuts 1 d.T, o.1 ∈ Ioo 0 (d.T : ℝ) ∧ ∀ i, ¬ring m i (d.T - o.1.toNNReal) := by
  let U := ⋃ i : ℤ, (fun t : Time => (d.T : ℝ) - t) '' {t | t ≤ d.T ∧ ring m i t}
  have hu : U.Countable := countable_iUnion fun i =>
    ((hm.1 i).2.2.2.1 d.T).countable.image _
  suffices hf : ∀ᵐ t ∂(ENNReal.ofReal 1 • volume.restrict (Ioo 0 (d.T : ℝ)) : Measure ℝ),
      t ∈ Ioo 0 (d.T : ℝ) ∧ ∀ i, ¬ring m i (d.T - t.toNNReal) from
    Measure.quasiMeasurePreserving_fst.ae hf
  refine Measure.ae_smul_measure ?_ _
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae (hu.ae_notMem volume)] with t ht h
  refine ⟨ht,fun i hi => h (mem_iUnion.mpr ⟨i,_,⟨tsub_le_self,hi⟩,?_⟩)⟩
  have hle : t.toNNReal ≤ d.T := Real.toNNReal_le_iff_le_coe.mpr ht.2.le
  change (d.T : ℝ) - ↑(d.T - t.toNNReal) = t
  rw [NNReal.coe_sub hle, Real.coe_toNNReal _ ht.1.le]
  ring

def front (d : Cuts.Data) (ρ : ℝ) := {q : Cut | q.1 ≤ d.n ^ (1-ρ/8)}
def back (d : Cuts.Data) := {q : Cut | (d.T:ℝ)/2 ≤ q.1}

lemma spatial (hv : AnchorVacancyLaws.{u}) (ht : 0 < d.T)
    (hs : Separated d.A d.right) (hl : 0 < L) {ω : Ω} {m : Counts}
    (hm : good m) (hw : ω ∈ E → d.WitnessEvent m C H)
    (hc : C * d.T ≤ d.n ^ (4:ℝ))
    (iw : Integrable (d.weight m) (cuts 1 d.T))
    (ir : Integrable (d.removed m L) (cuts 1 d.T))
    (ix : Integrable (clip d L m) (cuts 1 d.T))
    (iy : Integrable (meet d m) (cuts 1 d.T)) :
    d.mass m univ - kept d L (bulk d.n d.T ρ) m ≤
      d.mass m (front d ρ) + d.mass m (back d) + d.loss m L +
      Eᶜ.indicator (fun _ => d.mass m univ) ω := by
  have hf : MeasurableSet (front d ρ) := measurableSet_le measurable_fst measurable_const
  have hb : MeasurableSet (back d) := measurableSet_le measurable_const measurable_fst
  have hu := bulk_meas d.n d.T ρ
  have ie : Integrable (fun o => Eᶜ.indicator (fun _ => d.weight m o) ω) (cuts 1 d.T) := by
    by_cases h : ω ∈ Eᶜ
    · simp only [indicator_of_mem h]; exact iw
    · simp only [indicator_of_notMem h]; exact integrable_zero _ _ _
  have h := integral_mono_ae (iw.sub ((ix.indicator hu).add (iy.indicator hu)))
    ((((iw.indicator hf).add (iw.indicator hb)).add ir).add ie)
    (show ∀ᵐ o ∂cuts 1 d.T, _ from by
      filter_upwards [fresh hm d] with o ho
      exact compare_cut (ρ := ρ) hw hc ho.1 ho.2
        ((hv.2.1 _ ht _ _ hs).2 _ hm o ho.1).2.1 (clip_bounds ht hs hl hm ho.1))
  rw [integral_sub' iw ((ix.indicator hu).add (iy.indicator hu)),
    integral_add' (ix.indicator hu) (iy.indicator hu),
    integral_add' (((iw.indicator hf).add (iw.indicator hb)).add ir) ie,
    integral_add' ((iw.indicator hf).add (iw.indicator hb)) ir,
    integral_add' (iw.indicator hf) (iw.indicator hb),
    integral_indicator hu,integral_indicator hu,integral_indicator hf,integral_indicator hb] at h
  unfold Cuts.Data.mass kept Cuts.Data.loss
  rw [Measure.restrict_univ]
  by_cases he : ω ∈ Eᶜ
  · simpa only [indicator_of_mem he] using h
  · simpa only [indicator_of_notMem he,integral_zero] using h

end Restore

end TetrominoDeposition.Sh.Swap
