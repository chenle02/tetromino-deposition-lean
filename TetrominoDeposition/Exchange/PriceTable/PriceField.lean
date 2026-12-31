/-
Le Chen. Field 54 of Regular: measurability of price on good clocks.
-/
module

public import TetrominoDeposition.Exchange.PriceTable.PriceIntMeas

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceTable

open Graphical Cell

lemma price_meas_reg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : unitInterval} {N : Ω → Counts} {B : Ω → Bits}
    {W : ℕ → ℝ} {ζ g : ℝ} {good : Set Ω}
    (hMC : MarkedClocks α P N B) (hGood : GoodSet P N B ζ good) (n : ℕ) (l : Ordered.Offers) :
    Measurable (Function.uncurry ((priceFamily N B (α : ℝ) W ζ g good).sample n l).price) := by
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
  have hPI := priceIntMod (X := (Cut × Ω) × ℝ) (N := fun q => N q.1.2) (B := fun q => B q.1.2)
    (rfun := fun q => horReal - q.1.1.1) (bpf := fun q => q.2) (ofn := fun q => q.1.1)
    (hor := hor) (S := S_Z) (l := l) hN' hB' hrfun hbpf hofn horReal hhor hhr0 hS_Z hg_Z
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
      ((priceFamily N B (α : ℝ) W ζ g good).sample n l).price o ω =
        if ω ∈ good then
          ∫ bp in PriceSample.priceSet (N ω) (B ω) (Real.toNNReal (horReal - o.1)) hor l o,
            PriceSample.priceInt (N ω) (B ω) (Real.toNNReal (horReal - o.1)) hor l o bp
        else 0 := by
    rfl
  have heq : Function.uncurry ((priceFamily N B (α : ℝ) W ζ g good).sample n l).price =
      (fun x : Cut × Ω => if x.2 ∈ good then ∫ bp : ℝ, F_joint (x, bp) else 0) := by
    funext x
    show ((priceFamily N B (α : ℝ) W ζ g good).sample n l).price x.1 x.2 = _
    rw [hprice_val x.1 x.2]
    by_cases hx : x.2 ∈ good
    · have hint : (∫ bp : ℝ, F_joint (x, bp)) =
          ∫ bp in PriceSample.priceSet (N x.2) (B x.2) (Real.toNNReal (horReal - x.1.1)) hor l x.1,
            PriceSample.priceInt (N x.2) (B x.2) (Real.toNNReal (horReal - x.1.1)) hor l x.1 bp := by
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

end TetrominoDeposition.Exchange.PriceTable
