/-
Le Chen. T:sh-order, I13 R1. L:sh-i13. A joint representative on cuts and samples. Adapts
Sh.PositiveCuts.Law and Sh.UprightMassProofRead. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightPositiveCutsTarget
public import TetrominoDeposition.Graphical.Depth
public import TetrominoDeposition.Graphical.Arrivals
public import TetrominoDeposition.Bar.BarIdentities
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Classical NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.Refill.First

open Graphical (Time Counts Clocks good)
open Shells Cuts
open Shells.Variables (Scales radius)
open Exchange (Cut cuts bulk sixOptions)
open Anchor (pre post)
universe u v
open Graphical (ring arrival measurable_arrival depth_and_good arrival_of_ring)
open Exchange (Sample)
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {S : Scales} {g : ℝ → ℝ} {d : Data} {m : Counts} {o : Cut}
  {C c K b ρ ζ ε γ L J : ℝ}

lemma sigma (T : Time) : SigmaFinite (cuts 1 T) := by
  unfold cuts; simp only [ENNReal.ofReal_one,one_smul]; infer_instance

lemma ages (T : Time) : ∀ᵐ o ∂cuts 1 T, o.1 ∈ Ioo 0 (T : ℝ) := by
  unfold cuts; simp only [ENNReal.ofReal_one,one_smul]
  exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)

lemma quiet (hN : Clocks P N) (d : Data) :
    ∀ᵐ x ∂(cuts 1 d.H).prod P, ∀ i, ¬ Graphical.ring (N x.2) i (d.atCut (N x.2) x.1).r := by
  have := sigma d.H
  have avoid (a : ℤ) (i : ℕ) : ∀ᵐ x ∂P.prod (cuts 1 d.H),
      x.2.1 ≠ (d.H : ℝ) - arrival (N x.1) a d.H i := by
    refine (Measure.ae_prod_iff_ae_ae ?_).2 (ae_of_all _ fun ω => ?_)
    · exact (measurableSet_eq_fun measurable_snd.fst
        (measurable_const.sub ((measurable_arrival a d.H i).comp
          (hN.1.comp measurable_fst)).coe_nnreal_real)).compl
    · unfold cuts; simp only [ENNReal.ofReal_one,one_smul]
      have hn : ∀ᵐ t : ℝ, t ≠ (d.H : ℝ) - arrival (N ω) a d.H i := by
        rw [ae_iff]; simp
      exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_of_ae hn)
  have hh := (Measure.measurePreserving_swap (μ := cuts 1 d.H) (ν := P)).quasiMeasurePreserving.ae
    (ae_all_iff.mpr fun a => ae_all_iff.mpr (avoid a))
  filter_upwards [hh,Measure.quasiMeasurePreserving_fst.ae (ages d.H),
    Measure.quasiMeasurePreserving_snd.ae (depth_and_good hN).2] with x hx ht hn
  intro a hr
  change ring (N x.2) a ((d.H:ℝ) - x.1.1).toNNReal at hr
  have ht' : ((d.H:ℝ) - x.1.1).toNNReal = d.H - x.1.1.toNNReal := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr ht.2.le),
      NNReal.coe_sub (Real.toNNReal_le_iff_le_coe.mpr ht.2.le),
      Real.coe_toNNReal _ ht.1.le]
  rw [ht'] at hr
  obtain ⟨_,he⟩ := arrival_of_ring hn.1 hr (tsub_le_self (a := d.H))
  specialize hx a (leftLim (N x.2 a) (d.H - x.1.1.toNNReal))
  apply hx
  simp only [Prod.fst_swap, Prod.snd_swap,he,NNReal.coe_sub (show x.1.1.toNNReal ≤ d.H from Real.toNNReal_le_iff_le_coe.mpr ht.2.le),
    Real.coe_toNNReal x.1.1 ht.1.le]
  ring

structure Law (P : Measure Ω) (N : Ω → Counts) (d : Data) : Prop where
  integrable : Integrable (fun x => d.weight (N x.2) x.1) ((cuts 1 d.H).prod P)
  nonneg : ∀ᵐ x ∂(cuts 1 d.H).prod P, 0 ≤ d.weight (N x.2) x.1

lemma nonneg (d : Data) (m : Counts) (o : Cut) : 0 ≤ d.weight m o := by
  refine add_nonneg (integral_nonneg fun _ => add_nonneg (le_max_right _ _) (le_max_right _ _)) ?_
  unfold Witness.Datum.Y Bar.meetCount
  split_ifs <;> norm_num

/-- The cut and sample vary together. On the one good sample event all ages in
the open horizon give the price identity, including those with a ring. -/
lemma joint (U : PriceUnits) (hN : Clocks P N) (hd : d.Allowed S 4 (1/4)) :
    AEStronglyMeasurable (fun x : Cut × Ω => d.weight (N x.2) x.1) ((cuts 1 d.H).prod P) := by
  have ht : 0 < (d.H : ℝ) := zero_lt_one.trans_le (hd.1.trans hd.2.1)
  let z := Real.log d.H / Real.log 2 - 1
  have he : ((2 : ℕ) : ℝ) ^ (1 + z) = d.H := by
    unfold z
    rw [add_sub_cancel, Nat.cast_ofNat, Real.rpow_def_of_pos two_pos,
      mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne', Real.exp_log ht]
  obtain ⟨G,hG⟩ := Bar.exists_goodSet hN z
  let s := (Bar.barFamily N (fun _ => 0) z 0 G).sample 2 (uprightOffers d.list)
  have hr : s.Regular := Bar.barRegular (Bar.cutScoresMeas Bar.scoresMeas)
    (Bar.familyPrice Bar.scoresMeas) Bar.familyMeas Ω P N _ z _ G hN hG 2 _
  have := sigma d.H
  refine ((hr.price.div_const 16).add hr.meeting).aestronglyMeasurable.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ages d.H),
    Measure.quasiMeasurePreserving_snd.ae hG.2.1] with x ho hw
  have hm := hG.2.2.1 _ hw
  have hle : (d.atCut (N x.2) x.1).r ≤ d.H := Real.toNNReal_le_iff_le_coe.mpr
    (sub_le_self _ ho.1.le)
  have hh := (U _ hm _ d.H hle d.list x.1).2.2.1
  change s.price x.1 x.2 / 16 + s.meeting x.1 x.2 = _
  simp only [s,Bar.barFamily,he,Real.toNNReal_coe,ite_eq_left hw]
  exact congrArg (· + (d.atCut (N x.2) x.1).Y) hh

lemma law (U : PriceUnits) (hN : Clocks P N) (hd : d.Allowed S 4 (1/4))
    (hi : ∀ᵐ ω ∂P, Integrable (d.weight (N ω)) (cuts 1 d.H))
    (ht : Integrable (fun ω => d.mass (N ω) univ) P) : Law P N d := by
  have := sigma d.H
  refine ⟨(integrable_prod_iff' (joint U hN hd)).mpr ⟨hi,?_⟩,
    ae_of_all _ fun x => nonneg d _ _⟩
  refine ht.congr (ae_of_all _ fun ω => ?_)
  change d.mass (N ω) univ = _
  rw [Data.mass,Measure.restrict_univ]
  exact integral_congr_ae (ae_of_all _ fun o => (Real.norm_of_nonneg (nonneg d _ o)).symm)

def contributes (d : Data) (m : Counts) (o : Cut) :=
  (d.atCut m o).Quiet ∧ (d.atCut m o).Positive

lemma Law.contributes (h : Law P N d) (hN : Clocks P N) (hd : d.Allowed S 4 (1/4)) :
    ∀ᵐ x ∂mass P N d, First.contributes d (N x.2) x.1 := by
  have := sigma d.H
  refine (ae_withDensity_iff' h.integrable.aemeasurable.ennreal_ofReal).2 ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ages d.H),quiet hN d,
    Measure.quasiMeasurePreserving_snd.ae (depth_and_good hN).2] with x ht hq hm
  exact fun hpos => ⟨⟨hm,ht,fun i => (hd.2.2.2.2.2 i).1,hq⟩,
    ENNReal.ofReal_pos.mp (pos_of_ne_zero hpos)⟩

lemma Law.rect (h : Law P N d) {U : Set Cut} {E : Set Ω} (hu : MeasurableSet U)
    (he : MeasurableSet E) :
    mass P N d (U ×ˢ E) = ENNReal.ofReal (∫ ω in E, d.mass (N ω) U ∂P) := by
  have := sigma d.H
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

end TetrominoDeposition.Sh.Upright.Refill.First
