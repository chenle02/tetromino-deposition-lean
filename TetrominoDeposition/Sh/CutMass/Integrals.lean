/- Le Chen. B2–B4. Cut-space integrability and removal of the cap, Chapter 20. -/
module

public import TetrominoDeposition.Sh.CutMass.Witness
public import TetrominoDeposition.Graphical.Depth
public import TetrominoDeposition.Exchange.TimesCuts

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius)

universe u

open Vacancy

variable {S : Scales} {C₀ c₀ L : ℝ} {d : Data} {m : Counts}
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts}

lemma x_nonneg (d : Data) (m : Counts) (o : Cut) : 0 ≤ X m d.T d.A d.right o := by
  apply integral_nonneg
  intro b
  unfold gain
  split
  · exact add_nonneg (le_max_right _ _) (le_max_right _ _)
  · exact le_rfl

lemma le_weight (d : Data) (m : Counts) (o : Cut) : X m d.T d.A d.right o ≤ d.weight m o := by
  refine le_add_of_nonneg_right ?_
  unfold Y
  split_ifs <;> norm_num

lemma weight_nonneg (d : Data) (m : Counts) (o : Cut) : 0 ≤ d.weight m o :=
  (x_nonneg d m o).trans (le_weight d m o)

lemma mass_nonneg (d : Data) (m : Counts) (U : Set Cut) : 0 ≤ d.mass m U :=
  integral_nonneg (weight_nonneg d m)

/-- At each site there are only finitely many rings up to the horizon. -/
lemma fresh (hm : good m) (d : Data) :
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

lemma law (hr : AnchorRightSite.{u}) (hN : Clocks P N) (hd : d.Allowed S C₀ c₀) :
    RightLaw P N d.T d.A d.j d.r := by
  obtain ⟨_,_,h⟩ := hr
  exact (h Ω P N hN d.T (horizon hd) d.A d.r).1 _ (fun i => (hd.2.2.2.2.2 i).1)

lemma joint (hr : AnchorRightSite.{u}) (hN : Clocks P N) (hd : d.Allowed S C₀ c₀) :
    Integrable (fun p => d.weight (N p.2) p.1) ((cuts 1 d.T).prod P) := by
  have h := (law hr hN hd).2.2
  exact h.1.add h.2.1

lemma mass_meas (hr : AnchorRightSite.{u}) (hN : Clocks P N) (hd : d.Allowed S C₀ c₀)
    {U : Set Cut} (hU : MeasurableSet U) :
    AEStronglyMeasurable (fun ω => d.mass (N ω) U) P := by
  have hi := (joint hr hN hd).indicator (measurable_fst hU)
  have hm : Integrable (fun p => U.indicator (d.weight (N p.2)) p.1)
      ((cuts 1 d.T).prod P) := by
    refine hi.congr (.of_forall fun x => ?_)
    simp only [indicator,mem_preimage]
  have h := hm.integral_prod_right.aestronglyMeasurable
  simp_rw [integral_indicator hU] at h
  exact h

lemma mass_mono (hi : Integrable (d.weight m) (cuts 1 d.T)) (U : Set Cut) :
    d.mass m U ≤ d.mass m univ := by
  unfold Data.mass
  rw [Measure.restrict_univ]
  exact setIntegral_le_integral hi (.of_forall (weight_nonneg d m))

lemma removed_range (cap : CapReaders) (hd : d.Allowed S C₀ c₀) (hm : good m)
    (hL : 0 < L) {o : Cut} (ho : o.1 ∈ Ioo 0 (d.T : ℝ)) :
    d.removed m L o ∈ Icc 0 (d.weight m o) := by
  have h := ((cap d.T (horizon hd) _ _ (separated hd) L).2 hL m hm o ho).2
  exact ⟨sub_nonneg.mpr (h.2.trans (min_le_left _ _)),
    (sub_le_self _ h.1).trans (le_weight d m o)⟩

lemma removed_integrable (hr : AnchorRightSite.{u}) (cap : CapReaders)
    (hN : Clocks P N) (hd : d.Allowed S C₀ c₀) (hL : 0 < L) :
    Integrable (fun p => d.removed (N p.2) L p.1) ((cuts 1 d.T).prod P) := by
  choose g hg he using (cap d.T (horizon hd) _ _ (separated hd) L).1
  let f := fun t : ℤ × (Counts × ℝ × ℝ) => g t.1 t.2
  have hf : Measurable f := measurable_from_prod_countable_right hg
  have ha : ∀ᵐ x ∂(cuts 1 d.T).prod P, good (N x.2) ∧ x.1.1 ∈ Ioo 0 (d.T : ℝ) := by
    have ht : ∀ᵐ o ∂cuts 1 d.T, o.1 ∈ Ioo 0 (d.T : ℝ) :=
      Measure.quasiMeasurePreserving_fst.ae (Measure.ae_smul_measure
        (ae_restrict_mem measurableSet_Ioo) _)
    exact (Measure.quasiMeasurePreserving_snd.ae (depth_and_good hN).2).and
      (Measure.quasiMeasurePreserving_fst.ae ht)
  have hc : AEStronglyMeasurable (fun p => capped (N p.2) d.T d.A d.right p.1 L)
      ((cuts 1 d.T).prod P) := by
    have hh : Measurable (fun p : Cut × Ω => f (p.1.2,N p.2,p.1.1,0)) := by
      have := hN.1
      fun_prop
    refine hh.aestronglyMeasurable.congr ?_
    filter_upwards [ha] with p hp
    exact he p.1.2 _ hp.1 _ (Ioo_subset_Icc_self hp.2) _
  refine (joint hr hN hd).mono' ((law hr hN hd).2.2.1.aestronglyMeasurable.sub hc) ?_
  filter_upwards [ha] with p hp
  have hh := removed_range cap hd hp.1 hL hp.2
  rw [Real.norm_eq_abs,abs_of_nonneg hh.1]
  exact hh.2

lemma loss_range (cap : CapReaders) (hd : d.Allowed S C₀ c₀) (hm : good m)
    (hL : 0 < L) (hi : Integrable (d.removed m L) (cuts 1 d.T))
    (hw : Integrable (d.weight m) (cuts 1 d.T)) :
    d.loss m L ∈ Icc 0 (d.mass m univ) := by
  have h := (fresh hm d).mono (fun _ ho => removed_range cap hd hm hL ho.1)
  unfold Data.mass
  rw [Measure.restrict_univ]
  exact ⟨integral_nonneg_of_ae (h.mono fun _ ho => ho.1),
    integral_mono_ae hi hw (h.mono fun _ ho => ho.2)⟩

end TetrominoDeposition.Sh.Cuts.Parts
