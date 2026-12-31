/- Le Chen. R1. Positive cuts. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.PositiveCutsTarget
public import TetrominoDeposition.Graphical.Depth
public import TetrominoDeposition.Graphical.Arrivals
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Refill
open Graphical Shells Anchor Exchange Cuts
open Shells.Variables (Scales radius)
universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {d : Data} {S : Scales}

lemma sigma (T : Time) : SigmaFinite (cuts 1 T) := by
  unfold cuts; simp only [ENNReal.ofReal_one,one_smul]; infer_instance

lemma ages (T : Time) : ∀ᵐ o ∂cuts 1 T, o.1 ∈ Ioo 0 (T : ℝ) := by
  unfold cuts; simp only [ENNReal.ofReal_one,one_smul]
  exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)

lemma quiet (hN : Clocks P N) (d : Data) :
    ∀ᵐ x ∂(cuts 1 d.T).prod P, (trial d (N x.2) x.1).Quiet := by
  have := sigma d.T
  have avoid (a : ℤ) (i : ℕ) : ∀ᵐ x ∂P.prod (cuts 1 d.T),
      x.2.1 ≠ (d.T : ℝ) - arrival (N x.1) a d.T i := by
    refine (Measure.ae_prod_iff_ae_ae ?_).2 (ae_of_all _ fun ω => ?_)
    · exact (measurableSet_eq_fun measurable_snd.fst
        (measurable_const.sub ((measurable_arrival a d.T i).comp
          (hN.1.comp measurable_fst)).coe_nnreal_real)).compl
    · unfold cuts; simp only [ENNReal.ofReal_one,one_smul]
      have hn : ∀ᵐ t : ℝ, t ≠ (d.T : ℝ) - arrival (N ω) a d.T i := by
        rw [ae_iff]; simp
      exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_of_ae hn)
  have hh := (Measure.measurePreserving_swap (μ := cuts 1 d.T) (ν := P)).quasiMeasurePreserving.ae
    (ae_all_iff.mpr fun a => ae_all_iff.mpr (avoid a))
  filter_upwards [hh,Measure.quasiMeasurePreserving_fst.ae (ages d.T),
    Measure.quasiMeasurePreserving_snd.ae (depth_and_good hN).2] with x hx ht hn
  intro a hr
  change ring (N x.2) a (d.T - x.1.1.toNNReal) at hr
  obtain ⟨_,he⟩ := arrival_of_ring hn.1 hr (tsub_le_self (a := d.T))
  specialize hx a (leftLim (N x.2 a) (d.T - x.1.1.toNNReal))
  apply hx
  simp only [Prod.fst_swap, Prod.snd_swap,he,NNReal.coe_sub (show x.1.1.toNNReal ≤ d.T from Real.toNNReal_le_iff_le_coe.mpr ht.2.le),
    Real.coe_toNNReal x.1.1 ht.1.le]
  ring

structure Law (P : Measure Ω) (N : Ω → Counts) (d : Data) : Prop where
  integrable : Integrable (fun x => d.weight (N x.2) x.1) ((cuts 1 d.T).prod P)
  nonneg : ∀ᵐ x ∂(cuts 1 d.T).prod P, 0 ≤ d.weight (N x.2) x.1

lemma law (h : AnchorVacancyLaws.{u}) (hN : Clocks P N) (hd : d.Allowed S 4 (1/4)) :
    Law P N d := by
  have hs : Separated d.A d.right := fun i _ => (hd.2.2.2.2.2 i).1
  have ht : 0 < d.T := NNReal.coe_pos.mp (lt_of_lt_of_le zero_lt_one (hd.1.trans hd.2.1))
  obtain ⟨_,hx,hy⟩ := (h.2.2 Ω P N hN d.T ht).2 d.A d.right hs
  refine ⟨hx.2.2.2.1.add hy.2.1,?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ages d.T),
    Measure.quasiMeasurePreserving_snd.ae (depth_and_good hN).2] with x ht' hn
  obtain ⟨ha,hb,_⟩ := (h.2.1 _ ht _ _ hs).2 _ hn _ ht'
  exact add_nonneg ha hb

lemma Law.contributes (h : Law P N d) (hN : Clocks P N) :
    ∀ᵐ x ∂mass P N d, d.contributes (N x.2) x.1 := by
  refine (ae_withDensity_iff' h.integrable.aemeasurable.ennreal_ofReal).2 ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ages d.T),quiet hN d] with x ht hq
  exact fun hpos => ⟨ht,hq,ENNReal.ofReal_pos.mp (pos_of_ne_zero hpos)⟩

lemma Law.rect (h : Law P N d) {U : Set Cut} {E : Set Ω} (hu : MeasurableSet U)
    (he : MeasurableSet E) :
    mass P N d (U ×ˢ E) = ENNReal.ofReal (∫ ω in E, d.mass (N ω) U ∂P) := by
  have := sigma d.T
  have hi := h.integrable.integrableOn (s := U ×ˢ E)
  unfold mass
  rw [withDensity_apply _ (hu.prod he), ← ofReal_integral_eq_lintegral_ofReal hi
    (ae_restrict_of_ae h.nonneg)]
  unfold IntegrableOn at hi
  rw [← Measure.prod_restrict] at hi ⊢
  rw [integral_prod_symm _ hi]
  rfl

lemma Law.finite (h : Law P N d) : IsFiniteMeasure (mass P N d) := by
  constructor
  rw [← univ_prod_univ, h.rect MeasurableSet.univ MeasurableSet.univ]
  exact ENNReal.ofReal_lt_top

end TetrominoDeposition.Sh.Refill
