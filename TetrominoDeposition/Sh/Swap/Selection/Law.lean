/- Le Chen. J3-C. Clock and change laws with the full volume of both cuts. -/
module

public import TetrominoDeposition.Sh.Swap.First
public import TetrominoDeposition.Sh.Swap.MassPartsTarget
public import TetrominoDeposition.Exchange.TimesBulk
public import TetrominoDeposition.Exchange.Radii.Density
public import TetrominoDeposition.Exchange.Radii.Output

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Swap

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius side)

namespace Supply

variable {t : Trial} {G : Set Pairs}

/-- Only the operations are invoked at probability volume. The two factors
of the bulk volume are restored before using any weighted estimate. -/
lemma joint_preserves (hm : t.M.Law) (_hv : IsFiniteMeasure t.volume)
    (hz : t.volume univ ≠ 0) (hl : ∀ τ, IsProbabilityMeasure τ →
      OperationLaws t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T) t.M.μ τ) :
    t.M.Preserves t.T G t.law := by
  have hμ := hm.1
  have hν : IsProbabilityMeasure t.M.fresh := by unfold Space.fresh; infer_instance
  let a := t.volume univ
  let τ := a⁻¹ • t.volume
  have ha : a ≠ ∞ := measure_ne_top _ _
  have hτ : IsProbabilityMeasure τ := ⟨ENNReal.inv_mul_cancel hz ha⟩
  have eq : a • τ = t.volume := by
    unfold τ
    rw [smul_smul,ENNReal.mul_inv_cancel hz ha,one_smul]
  have he : t.law = (a*a) • Ordered.jointLaw τ t.M.μ := by
    change (t.volume.prod t.volume).prod (t.M.μ.prod t.M.μ) = _
    rw [Ordered.jointLaw,← eq,Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,
      Measure.prod_smul_left]
  have hf : t.law.prod t.M.fresh = (a*a) • (Ordered.jointLaw τ t.M.μ).prod t.M.fresh := by
    rw [he,Measure.prod_smul_left]
  have l := hl τ hτ
  constructor
  · rw [he]
    exact Measure.ae_smul_measure l.full _
  · intro d
    rw [he]
    exact (l.swap_law d).smul_measure _
  · intro d
    rw [hf,he]
    exact (l.fill_law d).smul_measure _
  · intro d
    rw [hf]
    exact Measure.ae_smul_measure (l.fresh d) _

variable {A : Type} [MeasurableSpace A] {κ : Measure A} {C : ℝ}

lemma integrate_cuts [IsProbabilityMeasure κ] (hm : t.M.Law) (_hv : IsFiniteMeasure t.volume)
    {f : Pairs × A → Pairs} (hf : Measurable f)
    (hd : ∀ o ∈ t.region ×ˢ t.region,
      ((t.M.fixed o).prod κ).map f ≤ ENNReal.ofReal C • t.M.fixed o) :
    (t.law.prod κ).map f ≤ ENNReal.ofReal C • t.law := by
  have hμ := hm.1
  have hν : IsProbabilityMeasure t.M.fresh := by unfold Space.fresh; infer_instance
  have hs : ∀ᵐ o ∂t.volume, o ∈ t.region := ae_restrict_mem (bulk_meas _ _ _)
  have hr : ∀ᵐ o ∂t.volume.prod t.volume, o ∈ t.region ×ˢ t.region :=
    (Measure.quasiMeasurePreserving_fst.ae hs).and (Measure.quasiMeasurePreserving_snd.ae hs)
  let V := t.volume.prod t.volume
  have pa := (measurePreserving_prodAssoc V t.M.fresh κ).symm MeasurableEquiv.prodAssoc
  refine Measure.le_iff.mpr fun E hE => ?_
  change (((V.prod t.M.fresh).prod κ).map f) E ≤ (ENNReal.ofReal C • V.prod t.M.fresh) E
  rw [Measure.map_apply hf hE,← pa.measure_preimage (hf hE).nullMeasurableSet,
    Measure.prod_apply (pa.measurable (hf hE)),smul_apply,Measure.prod_apply hE,smul_eq_mul,
    ← lintegral_const_mul _ (measurable_measure_prodMk_left hE)]
  refine lintegral_mono_ae ?_
  filter_upwards [hr] with o ho
  have h := hd o ho E
  have pb := (measurePreserving_prodAssoc (Measure.dirac o) t.M.fresh κ).symm
    MeasurableEquiv.prodAssoc
  unfold Space.fixed at h
  rw [Measure.map_apply hf hE,← pb.measure_preimage (hf hE).nullMeasurableSet,
    smul_apply,smul_eq_mul,Measure.dirac_prod,Measure.dirac_prod,
    Measure.map_apply measurable_prodMk_left (pb.measurable (hf hE)),
    Measure.map_apply measurable_prodMk_left hE] at h
  exact h

end Supply

end TetrominoDeposition.Sh.Swap
