/-
Le Chen. Fields 55, 62 and 64 of Regular: the truncated price is jointly
measurable, nonnegative and at most 4L².
-/
module

public import TetrominoDeposition.Exchange.PriceTable.PriceField

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceTable

open Graphical Cell

section Model

variable {X : Type*} [MeasurableSpace X] {N : X → Counts} {B : X → Bits}
    {rfun bpf : X → ℝ} {ofn : X → Cut} {S : Set X}

def cappedIntMod (hN : Measurable N) (hB : Measurable B) (hrfun : Measurable rfun)
    (hbpf : Measurable bpf) (hofn : Measurable ofn) (hor : Time) (horReal : ℝ)
    (hhor : (hor : ℝ) = horReal) (hhr0 : 0 ≤ horReal) (l : Ordered.Offers) (L : ℝ)
    (hS : MeasurableSet S) (hg : ∀ x ∈ S, Graphical.good (N x)) :
    RealMod S (fun x => PriceSample.cappedInt (N x) (B x) (Real.toNNReal (rfun x)) hor l
      (ofn x) L (bpf x)) := by
  have u := RealMod.ofWb (uW_model (l := l) hN hB hrfun hbpf hofn horReal hhor hhr0 hS hg)
  have w := RealMod.ofWb (wW_model (l := l) hN hB hrfun hbpf hofn horReal hhor hhr0 hS hg)
  have hA := RealMod.ofWb (hA_model (l := l) hN hB hrfun hbpf hofn horReal hhor hhr0 hS hg)
  have hB' := RealMod.ofWb (hB_model (l := l) hN hB hrfun hbpf hofn horReal hhor hhr0 hS hg)
  have gA := gA_model hN hB hrfun hbpf hofn hor horReal hhor hhr0 l hS hg
  have gB := gB_model hN hB hrfun hbpf hofn hor horReal hhor hhr0 l hS hg
  have mA := RealMod.ofWb (WbMeas.mABotW hN hB hor l hS hg)
  have mJ := RealMod.ofWb (WbMeas.mJBotW hN hB hor l hS hg)
  have bp : RealMod S bpf := ⟨bpf, hbpf, fun _ _ => rfl⟩
  have c := RealMod.constR (S := S) L
  have m := ((mA.maxR (mJ.addR bp)).subR c)
  have e1 := c.minR ((((u.minR w).addR hA).subR (gA.maxR m)).maxR (RealMod.constR 0))
  have e2 := c.minR ((((u.minR w).addR hB').subR (gB.maxR m)).maxR (RealMod.constR 0))
  have d := bp.subR (mA.subR mJ)
  have hC : MeasurableSet {x | |d.val x| ≤ L} :=
    measurableSet_le (continuous_abs.measurable.comp d.meas) measurable_const
  refine (RealMod.iteR hC (e1.addR e2) (RealMod.constR 0)).congr fun x hx => ?_
  have hd : (x ∈ {x | |d.val x| ≤ L}) ↔
      |bpf x - PriceSample.deltaVal (N x) (B x) hor l| ≤ L := by
    show |d.val x| ≤ L ↔ _
    rw [← d.eq x hx]
    rfl
  simp only [PriceSample.cappedInt, hd]
  rfl

end Model

lemma capped_meas_reg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : unitInterval} {N : Ω → Counts} {B : Ω → Bits}
    {W : ℕ → ℝ} {ζ g : ℝ} {good : Set Ω}
    (hMC : MarkedClocks α P N B) (hGood : GoodSet P N B ζ good) (n : ℕ) (l : Ordered.Offers) (L : ℝ) :
    Measurable (Function.uncurry (((priceFamily N B (α : ℝ) W ζ g good).sample n l).capped L)) := by
  have hN : Measurable N := hMC.1.1
  have hB : Measurable B := hMC.2.1
  have hS : MeasurableSet good := hGood.1
  have hg : ∀ ω ∈ good, Graphical.good (N ω) := hGood.2.2.1
  let horReal : ℝ := (n : ℝ) ^ (1 + ζ)
  let hor : Time := horReal.toNNReal
  have hhr0 : 0 ≤ horReal := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hhor : (hor : ℝ) = horReal := Real.coe_toNNReal _ hhr0
  have hproj : Measurable (fun q : (Cut × Ω) × ℝ => q.1.2) := by fun_prop
  have hN' : Measurable (fun q : (Cut × Ω) × ℝ => N q.1.2) := hN.comp hproj
  have hB' : Measurable (fun q : (Cut × Ω) × ℝ => B q.1.2) := hB.comp hproj
  let S_Z : Set ((Cut × Ω) × ℝ) := {q | q.1.2 ∈ good}
  have hS_Z : MeasurableSet S_Z := hS.preimage hproj
  have hg_Z : ∀ q ∈ S_Z, Graphical.good ((fun q : (Cut × Ω) × ℝ => N q.1.2) q) := by
    intro q hq
    exact hg q.1.2 hq
  have hrfun : Measurable (fun q : (Cut × Ω) × ℝ => horReal - q.1.1.1) := by fun_prop
  have hbpf : Measurable (fun q : (Cut × Ω) × ℝ => q.2) := by fun_prop
  have hofn : Measurable (fun q : (Cut × Ω) × ℝ => q.1.1) := by fun_prop
  have hPS := priceSet_measJ (X := (Cut × Ω) × ℝ) (N := fun q => N q.1.2) (B := fun q => B q.1.2)
    (rfun := fun q => horReal - q.1.1.1) (bpf := fun q => q.2) (ofn := fun q => q.1.1)
    (hor := hor) (S := S_Z) (l := l) hN' hB' hrfun hbpf hofn horReal hhor hhr0 hS_Z hg_Z
  have hPI := cappedIntMod (X := (Cut × Ω) × ℝ) (N := fun q => N q.1.2) (B := fun q => B q.1.2)
    (rfun := fun q => horReal - q.1.1.1) (bpf := fun q => q.2) (ofn := fun q => q.1.1)
    (hor := hor) (S := S_Z) (l := l) hN' hB' hrfun hbpf hofn horReal hhor hhr0 L hS_Z hg_Z
  let PS_set : Set ((Cut × Ω) × ℝ) :=
    {q | q ∈ S_Z ∧ q.2 ∈ PriceSample.priceSet (N q.1.2) (B q.1.2)
      (Real.toNNReal (horReal - q.1.1.1)) hor l q.1.1}
  have hPSm : MeasurableSet PS_set := hPS
  let Fval : ((Cut × Ω) × ℝ) → ℝ := hPI.val
  have hFvalm : Measurable Fval := hPI.meas
  let F_joint : ((Cut × Ω) × ℝ) → ℝ := PS_set.indicator Fval
  have hFjoint_m : Measurable F_joint := Measurable.indicator hFvalm hPSm
  have hFjoint_sm : StronglyMeasurable F_joint := hFjoint_m.stronglyMeasurable
  have hInt_sm : StronglyMeasurable (fun x : Cut × Ω => ∫ bp : ℝ, F_joint (x, bp)) :=
    StronglyMeasurable.integral_prod_right' hFjoint_sm
  have hInt_m : Measurable (fun x : Cut × Ω => ∫ bp : ℝ, F_joint (x, bp)) := hInt_sm.measurable
  have hsec (o : Cut) (ω : Ω) (hωS : ω ∈ good) :
      MeasurableSet (PriceSample.priceSet (N ω) (B ω) (Real.toNNReal (horReal - o.1)) hor l o) := by
    let π : ℝ → (Cut × Ω) × ℝ := fun bp => ((o, ω), bp)
    have hπ : Measurable π := by fun_prop
    have hpre : π ⁻¹' PS_set =
        PriceSample.priceSet (N ω) (B ω) (Real.toNNReal (horReal - o.1)) hor l o := by
      ext bp
      simp [π, PS_set, S_Z, hωS]
    rw [← hpre]
    exact hPSm.preimage hπ
  have hprice_val (o : Cut) (ω : Ω) :
      ((priceFamily N B (α : ℝ) W ζ g good).sample n l).capped L o ω =
        if ω ∈ good then
          ∫ bp in PriceSample.priceSet (N ω) (B ω) (Real.toNNReal (horReal - o.1)) hor l o,
            PriceSample.cappedInt (N ω) (B ω) (Real.toNNReal (horReal - o.1)) hor l o L bp
        else 0 := by
    rfl
  have heq : Function.uncurry (((priceFamily N B (α : ℝ) W ζ g good).sample n l).capped L) =
      (fun x : Cut × Ω => if x.2 ∈ good then ∫ bp : ℝ, F_joint (x, bp) else 0) := by
    funext x
    show ((priceFamily N B (α : ℝ) W ζ g good).sample n l).capped L x.1 x.2 = _
    rw [hprice_val x.1 x.2]
    by_cases hx : x.2 ∈ good
    · have hint : (∫ bp : ℝ, F_joint (x, bp)) =
          ∫ bp in PriceSample.priceSet (N x.2) (B x.2) (Real.toNNReal (horReal - x.1.1)) hor l x.1,
            PriceSample.cappedInt (N x.2) (B x.2) (Real.toNNReal (horReal - x.1.1)) hor l x.1 L bp := by
        rw [← MeasureTheory.integral_indicator (hsec x.1 x.2 hx)]
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro bp
        by_cases hbp : bp ∈ PriceSample.priceSet (N x.2) (B x.2)
            (Real.toNNReal (horReal - x.1.1)) hor l x.1
        · have hmem : (x, bp) ∈ PS_set := by
            simp [PS_set, S_Z, hx, hbp]
          have hval := hPI.eq (x, bp) (show (x, bp) ∈ S_Z from hx)
          simp only [F_joint, Set.indicator_of_mem hmem, Set.indicator_of_mem hbp]
          exact hval.symm
        · have hnotmem : (x, bp) ∉ PS_set := by
            intro hm
            exact hbp hm.2
          simp only [F_joint, Set.indicator_of_notMem hnotmem, Set.indicator_of_notMem hbp]
      simp only [hx, ite_true]
      exact hint.symm
    · simp only [hx, ite_false]
  rw [heq]
  exact Measurable.ite (hS.preimage measurable_snd) hInt_m measurable_const

section Bounds

variable {n : Counts} {b : Bits} {r hor : Time} {l : Ordered.Offers} {o : Cut} {L bp : ℝ}

lemma cappedInt_nonneg (hL : 0 < L) : 0 ≤ PriceSample.cappedInt n b r hor l o L bp := by
  unfold PriceSample.cappedInt
  split_ifs
  · exact add_nonneg (le_min hL.le (le_max_right _ _)) (le_min hL.le (le_max_right _ _))
  · exact le_rfl

lemma cappedInt_le_ind (hL : 0 < L) : PriceSample.cappedInt n b r hor l o L bp ≤
    (Icc (PriceSample.deltaVal n b hor l - L) (PriceSample.deltaVal n b hor l + L)).indicator
      (fun _ => 2*L) bp := by
  unfold PriceSample.cappedInt
  split_ifs with h
  · rw [indicator_of_mem (by rw [abs_le] at h; exact ⟨by linarith, by linarith⟩)]
    exact (add_le_add (min_le_left _ _) (min_le_left _ _)).trans (by linarith)
  · exact indicator_nonneg (fun _ _ => by linarith) _

lemma cappedInt_integral_le (hL : 0 < L) (A : Set ℝ) :
    ∫ bp in A, PriceSample.cappedInt n b r hor l o L bp ≤ 4*L^2 := by
  let d := PriceSample.deltaVal n b hor l
  let I := Icc (d-L) (d+L)
  have hi : Integrable (I.indicator fun _ : ℝ => 2*L) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
  calc ∫ bp in A, PriceSample.cappedInt n b r hor l o L bp
      ≤ ∫ bp in A, I.indicator (fun _ => 2*L) bp :=
        integral_mono_of_nonneg (.of_forall fun _ => cappedInt_nonneg hL) hi.integrableOn
          (.of_forall fun _ => cappedInt_le_ind hL)
    _ ≤ ∫ bp, I.indicator (fun _ => 2*L) bp :=
        setIntegral_le_integral hi (.of_forall fun _ => indicator_nonneg (fun _ _ => by linarith) _)
    _ = 4*L^2 := by
        rw [integral_indicator measurableSet_Icc, setIntegral_const, measureReal_def,
          Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
        ring

end Bounds

section Fields

variable {Ω : Type*} [MeasurableSpace Ω] {N : Ω → Counts} {B : Ω → Bits} {α ζ g : ℝ}
  {W : ℕ → ℝ} {good : Set Ω}

lemma capped_nonneg_reg (n : ℕ) (l : Ordered.Offers) (L : ℝ) (o : Cut) (ω : Ω) (hL : 0 < L) :
    0 ≤ ((priceFamily N B α W ζ g good).sample n l).capped L o ω := by
  simp only [priceFamily]
  split_ifs
  · exact integral_nonneg fun _ => cappedInt_nonneg hL
  · exact le_rfl

lemma capped_cap_reg (n : ℕ) (l : Ordered.Offers) (L : ℝ) (o : Cut) (ω : Ω) (hL : 0 < L) :
    ((priceFamily N B α W ζ g good).sample n l).capped L o ω ≤ 4*L^2 := by
  simp only [priceFamily]
  split_ifs
  · exact cappedInt_integral_le hL _
  · positivity

end Fields

end TetrominoDeposition.Exchange.PriceTable
