/- Le Chen. J1–J3. Normalize the bulk for the clock laws, then restore both volume factors. -/
module

public import TetrominoDeposition.Sh.Swap.Tests
public import TetrominoDeposition.Sh.VacancyCapReaders
public import TetrominoDeposition.Exchange.TimesBulk
public import TetrominoDeposition.Exchange.TimesRare

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Swap

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius side)

namespace Trial

variable {t : Trial} {x : Pairs} {τ : Measure Cut}

/-- Only the time and intensity fields enter the cut-volume estimates. -/
def cutFamily (ζ : ℝ) : Exchange.Family Unit :=
  ⟨1,fun _ => 0,ζ,0,fun _ _ => ⟨fun _ _ => 0,fun _ _ _ => 0,fun _ _ => 0,
    ∅,fun _ => ∅,fun _ => 0,fun _ => 0⟩⟩

def scale (t : Trial) := t.volume univ

lemma scale_eq (t : Trial) : t.scale = cuts 1 t.T t.region := Measure.restrict_apply_univ _

lemma normalize (hn : 1 ≤ t.n) (hζ : t.B.ζ < 1/2) (hz : t.scale ≠ 0) :
    ∃ τ : Measure Cut, IsProbabilityMeasure τ ∧ t.volume = t.scale • τ ∧
      t.scale ≤ ENNReal.ofReal (3 * (t.n:ℝ)^(11/2:ℝ)) := by
  have hu : t.scale ≤ ENNReal.ofReal (3 * (t.n:ℝ)^(11/2:ℝ)) := by
    rw [scale_eq]
    exact Family.bulk_upper (F := cutFamily t.B.ζ) le_rfl hζ _ hn
  have ht := (hu.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨t.scale⁻¹ • t.volume,⟨?_⟩,?_,hu⟩
  · exact ENNReal.inv_mul_cancel hz ht
  rw [smul_smul,ENNReal.mul_inv_cancel hz ht,one_smul]

lemma interior_ae [IsProbabilityMeasure τ] (hM : t.M.Law) (hn : 1 ≤ t.n)
    (hz : t.scale ≠ 0) (he : t.volume = t.scale • τ) :
    ∀ᵐ x ∂Ordered.jointLaw τ t.M.μ, t.InteriorCuts x := by
  have hm := hM.1
  have hu : ∀ᵐ o ∂τ, o ∈ t.region := by
    have ha : ∀ᵐ o ∂t.volume, o ∈ t.region := ae_restrict_mem (bulk_meas _ _ _)
    rw [he,ae_iff,smul_apply,smul_eq_mul,mul_eq_zero] at ha
    exact ae_iff.mpr (ha.resolve_left hz)
  have hq : ∀ᵐ o ∂τ.prod τ, o.1 ∈ t.region ∧ o.2 ∈ t.region :=
    (Measure.quasiMeasurePreserving_fst.ae hu).and (Measure.quasiMeasurePreserving_snd.ae hu)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hq] with x hx k
  have ho : side k x.1 ∈ t.region := by cases k; exact hx.2; exact hx.1
  have hn' : (0:ℝ) < t.n := by exact_mod_cast hn
  have h1 : 0 < (side k x.1).1 := lt_of_lt_of_le (Real.rpow_pos_of_pos hn' _) ho.1
  exact ⟨h1,by linarith [ho.2.1]⟩

lemma crude (hL : 1 ≤ t.L) (ha : t.Allowed) (hx : t.InteriorCuts x)
    (hw : ∀ k, good (counts (side k x.2))) :
    Ordered.mass t.weights x ≤ (4*t.L^2+2)^2 := by
  have hs (k : Bool) : 0 ≤ (t.weights x k).1 + (t.weights x k).2 ∧
      (t.weights x k).1 + (t.weights x k).2 ≤ 4*t.L^2+2 := by
    have ht := (hx k).1.trans (hx k).2
    have h₁ : Separated (Cuts.ofOffers (t.lists k)) (Cuts.single (t.lists k).j 0) :=
      fun i _ => ((ha k).2 i).1
    have h₂ : (side k x.1).1 ∈ Ioo 0 (t.T.toNNReal : ℝ) := by
      rw [Real.coe_toNNReal _ ht.le]; exact hx k
    have h := ((Vacancy.capReaders _ (Real.toNNReal_pos.mpr ht) _ _ h₁ t.L).2
      (by linarith) _ (hw k) _ h₂).2
    have h3 : (t.weights x k).1 ∈ Icc 0 (4*t.L^2) := ⟨h.1,h.2.trans (min_le_right _ _)⟩
    have h4 : (t.weights x k).2 ∈ Icc (0:ℝ) 2 := by
      change Vacancy.Y _ _ _ _ _ ∈ _
      unfold Vacancy.Y
      split_ifs <;> norm_num
    exact ⟨add_nonneg h3.1 h4.1,add_le_add h3.2 h4.2⟩
  rw [sq (4*t.L^2+2)]
  exact mul_le_mul (hs false).2 (hs true).2 (hs true).1 (by positivity)

lemma mass_le [IsProbabilityMeasure τ] (hM : t.M.Law)
    (ha : t.Allowed) (hL : 1 ≤ t.L) (he : t.volume = t.scale • τ)
    (hi : ∀ᵐ x ∂Ordered.jointLaw τ t.M.μ, t.InteriorCuts x) (E : Set Pairs) :
    t.mass E ≤ t.scale * t.scale * (ENNReal.ofReal ((4*t.L^2+2)^2) *
      Ordered.jointLaw τ t.M.μ E) := by
  have hm := hM.1
  have hg := (depth_and_good hM.2.1).2
  have hq : ∀ᵐ w ∂t.M.μ.prod t.M.μ, good (counts w.1) ∧ good (counts w.2) :=
    (Measure.quasiMeasurePreserving_fst.ae hg).and (Measure.quasiMeasurePreserving_snd.ae hg)
  have h : ∀ᵐ x ∂Ordered.jointLaw τ t.M.μ, Ordered.mass t.weights x ≤ (4*t.L^2+2)^2 := by
    filter_upwards [hi,Measure.quasiMeasurePreserving_snd.ae hq] with x hx hw
    exact crude hL ha hx fun k => by cases k; exact hw.2; exact hw.1
  have e : t.law = (t.scale * t.scale) • Ordered.jointLaw τ t.M.μ := by
    unfold law Ordered.jointLaw
    rw [he,Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,Measure.prod_smul_left]
  rw [mass,e,Measure.restrict_smul,lintegral_smul_measure]
  apply mul_le_mul_right
  rw [← setLIntegral_const]
  exact lintegral_mono_ae (ae_restrict_of_ae (h.mono fun _ he => ENNReal.ofReal_le_ofReal he))

end Trial

end TetrominoDeposition.Sh.Swap
