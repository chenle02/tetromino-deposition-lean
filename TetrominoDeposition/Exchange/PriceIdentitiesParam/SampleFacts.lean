/-
Regularity and pointwise bounds for `priceFamilyP` at arbitrary horizon function,
slack and cell parameters: adapts the X01/X02 `Sample.Regular` field proofs
(generic in horizon `hor` and `horReal`) to `GoodSetP` and `priceFamilyP`.
-/
module

public import TetrominoDeposition.Exchange.PriceIdentitiesParamTarget
public import TetrominoDeposition.Exchange.PriceTableClosure
public import TetrominoDeposition.Exchange.PriceIdentity.SamplePriceFacts

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange

open Graphical Cell

universe u

namespace D1

open PriceTable PriceSample

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {B : Ω → Bits} {W : ℕ → ℝ} {g : ℝ}
  {horFn : ℕ → ℝ} {slackCap siteCap : ℕ → ℝ → ℝ} {cell : ℝ} {good : Set Ω}

lemma price_nonnegP (n : ℕ) (l : Ordered.Offers) (o : Cut) (ω : Ω) :
    0 ≤ ((priceFamilyP N B (α : ℝ) horFn W g slackCap siteCap cell good).sample n l).price o ω := by
  change 0 ≤ (if ω ∈ good then _ else (0 : ℝ))
  split_ifs with hw
  · exact integral_nonneg_of_ae (Filter.Eventually.of_forall fun _ => PriceTable.priceInt_nonneg)
  · exact le_rfl

omit [IsProbabilityMeasure P] in
lemma price_measP (hMC : MarkedClocks α P N B) (hGP : GoodSetP P N B horFn good)
    (n : ℕ) (l : Ordered.Offers) (hhor_n : 0 ≤ horFn n) :
    Measurable (Function.uncurry ((priceFamilyP N B (α : ℝ) horFn W g slackCap siteCap cell good).sample n l).price) := by
  have hN : Measurable N := hMC.1.1
  have hB : Measurable B := hMC.2.1
  have hS : MeasurableSet good := hGP.1
  have hg : ∀ ω ∈ good, Graphical.good (N ω) := hGP.2.2.1
  let horReal : ℝ := horFn n
  let hor : Time := horReal.toNNReal
  have hhr0 : 0 ≤ horReal := hhor_n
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
      ((priceFamilyP N B (α : ℝ) horFn W g slackCap siteCap cell good).sample n l).price o ω =
        if ω ∈ good then
          ∫ bp in PriceSample.priceSet (N ω) (B ω) (Real.toNNReal (horReal - o.1)) hor l o,
            PriceSample.priceInt (N ω) (B ω) (Real.toNNReal (horReal - o.1)) hor l o bp
        else 0 := by
    rfl
  have heq : Function.uncurry ((priceFamilyP N B (α : ℝ) horFn W g slackCap siteCap cell good).sample n l).price =
      (fun x : Cut × Ω => if x.2 ∈ good then ∫ bp : ℝ, F_joint (x, bp) else 0) := by
    funext x
    show ((priceFamilyP N B (α : ℝ) horFn W g slackCap siteCap cell good).sample n l).price x.1 x.2 = _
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

omit [IsProbabilityMeasure P] in
lemma capped_measP (hMC : MarkedClocks α P N B) (hGP : GoodSetP P N B horFn good)
    (n : ℕ) (l : Ordered.Offers) (L : ℝ) (hhor_n : 0 ≤ horFn n) :
    Measurable (Function.uncurry (((priceFamilyP N B (α : ℝ) horFn W g slackCap siteCap cell good).sample n l).capped L)) := by
  have hN : Measurable N := hMC.1.1
  have hB : Measurable B := hMC.2.1
  have hS : MeasurableSet good := hGP.1
  have hg : ∀ ω ∈ good, Graphical.good (N ω) := hGP.2.2.1
  let horReal : ℝ := horFn n
  let hor : Time := horReal.toNNReal
  have hhr0 : 0 ≤ horReal := hhor_n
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
      ((priceFamilyP N B (α : ℝ) horFn W g slackCap siteCap cell good).sample n l).capped L o ω =
        if ω ∈ good then
          ∫ bp in PriceSample.priceSet (N ω) (B ω) (Real.toNNReal (horReal - o.1)) hor l o,
            PriceSample.cappedInt (N ω) (B ω) (Real.toNNReal (horReal - o.1)) hor l o L bp
        else 0 := by
    rfl
  have heq : Function.uncurry (((priceFamilyP N B (α : ℝ) horFn W g slackCap siteCap cell good).sample n l).capped L) =
      (fun x : Cut × Ω => if x.2 ∈ good then ∫ bp : ℝ, F_joint (x, bp) else 0) := by
    funext x
    show ((priceFamilyP N B (α : ℝ) horFn W g slackCap siteCap cell good).sample n l).capped L x.1 x.2 = _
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

omit [IsProbabilityMeasure P] in
lemma meeting_measP (hMC : MarkedClocks α P N B) (hGP : GoodSetP P N B horFn good)
    (n : ℕ) (l : Ordered.Offers) (hhor_n : 0 ≤ horFn n) :
    Measurable (Function.uncurry ((priceFamilyP N B (α : ℝ) horFn W g slackCap siteCap cell good).sample n l).meeting) := by
  have hN : Measurable N := hMC.1.1
  have hB : Measurable B := hMC.2.1
  have hSgood : MeasurableSet good := hGP.1
  have hg : ∀ ω ∈ good, Graphical.good (N ω) := hGP.2.2.1
  let horReal : ℝ := horFn n
  let hor : Time := horReal.toNNReal
  have hhr0 : 0 ≤ horReal := hhor_n
  have hhor : (hor : ℝ) = horReal := Real.coe_toNNReal _ hhr0
  have hR2 := PriceTable.DoubleRing.meetingR2 hMC.1.1 hMC.2.1 hSgood hg hor horReal l
  have hD1m := MeetingR.insR1Domain_meas hSgood hN hg hor horReal
  have hz0 : Measurable (fun p : Cut × Ω => p.1.2) := measurable_snd.comp measurable_fst
  have hz1 : Measurable (fun p : Cut × Ω => p.1.2 + 1) := hz0.add_const 1
  have hE0 : MeasurableSet {p : Cut × Ω | p.2 ∈ good ∧
      PriceSample.insEvent (N p.2) (B p.2) hor horReal l p.1 p.1.2} :=
    insEvent_good_meas_of_parts hN hB hSgood hg hhr0 hhor hD1m
      (fun p : Cut × Ω => p.1.2) hz0 hR2.1
  have hE1 : MeasurableSet {p : Cut × Ω | p.2 ∈ good ∧
      PriceSample.insEvent (N p.2) (B p.2) hor horReal l p.1 (p.1.2 + 1)} :=
    insEvent_good_meas_of_parts hN hB hSgood hg hhr0 hhor hD1m
      (fun p : Cut × Ω => p.1.2 + 1) hz1 hR2.2
  let E0 : Set (Cut × Ω) := {p | p.2 ∈ good ∧
    PriceSample.insEvent (N p.2) (B p.2) hor horReal l p.1 p.1.2}
  let E1 : Set (Cut × Ω) := {p | p.2 ∈ good ∧
    PriceSample.insEvent (N p.2) (B p.2) hor horReal l p.1 (p.1.2 + 1)}
  have hE0m : MeasurableSet E0 := hE0
  have hE1m : MeasurableSet E1 := hE1
  have hm_val (o : Cut) (ω : Ω) :
      ((priceFamilyP N B (α : ℝ) horFn W g slackCap siteCap cell good).sample n l).meeting o ω =
        if ω ∈ good then PriceSample.meetCount (N ω) (B ω) hor horReal l o else 0 := by
    rfl
  have hfn : Function.uncurry ((priceFamilyP N B (α : ℝ) horFn W g slackCap siteCap cell good).sample n l).meeting =
      (fun p : Cut × Ω => E0.indicator (fun _ => (1:ℝ)) p + E1.indicator (fun _ => (1:ℝ)) p) := by
    funext p
    show ((priceFamilyP N B (α : ℝ) horFn W g slackCap siteCap cell good).sample n l).meeting p.1 p.2 = _
    rw [hm_val]
    by_cases hp : p.2 ∈ good <;> by_cases h0 : PriceSample.insEvent (N p.2) (B p.2) hor horReal l p.1 p.1.2 <;>
      by_cases h1 : PriceSample.insEvent (N p.2) (B p.2) hor horReal l p.1 (p.1.2 + 1) <;>
      simp [PriceSample.meetCount, E0, E1, Set.indicator, hp, h0, h1, horReal, hor] at *
  rw [hfn]
  exact (Measurable.indicator measurable_const hE0m).add
    (Measurable.indicator measurable_const hE1m)

omit [IsProbabilityMeasure P] in
lemma reach_measP (hMC : MarkedClocks α P N B) (hGP : GoodSetP P N B horFn good)
    (n : ℕ) (l : Ordered.Offers) :
    Measurable ((priceFamilyP N B (α : ℝ) horFn W g slackCap siteCap cell good).sample n l).reach := by
  let T : ℝ := horFn n
  let E (i : ℚ × ℤ × ℤ) : Set Ω :=
    {_ω | 0 ≤ (i.1:ℝ) ∧ (i.1:ℝ) ≤ T ∧ (i.2.2 = l.j ∨ ∃ k : Fin l.size, l.site k = i.2.2)} ∩
    {ω | ω ∈ good ∧ passage (N ω) (Cell.marks (B ω)) (T - (i.1:ℝ)).toNNReal T.toNNReal
      i.2.1 i.2.2 ≠ ⊥}
  have hE (i) : MeasurableSet (E i) := (MeasurableSet.const _).inter
    (passage_event_meas hMC.1.1 hMC.2.1 hGP.1 hGP.2.2.1 _ _ _ _)
  have he : ((priceFamilyP N B (α : ℝ) horFn W g slackCap siteCap cell good).sample n l).reach = fun ω =>
      if ω ∈ good then sSup {x : ℝ | ∃ i, ω ∈ E i ∧ x = |(i.2.1:ℝ)|} else 0 := by
    funext ω
    change (if ω ∈ good then reachVal (N ω) (B ω) T.toNNReal T l else 0) = _
    split_ifs with hω
    · unfold reachVal
      refine congrArg sSup (Set.ext fun x => ?_)
      constructor
      · rintro ⟨q, y, st, h1, h2, h3, h4, h5⟩
        exact ⟨(q, y, st), ⟨⟨h1, h2, h3⟩, hω, h4⟩, h5⟩
      · rintro ⟨⟨q, y, st⟩, ⟨⟨h1, h2, h3⟩, _, h4⟩, h5⟩
        exact ⟨q, y, st, h1, h2, h3, h4, h5⟩
    · rfl
  rw [he]
  exact Measurable.ite hGP.1 (sSup_index_meas hE _) measurable_const

omit [IsProbabilityMeasure P] in
lemma steps_measP (hMC : MarkedClocks α P N B) (hGP : GoodSetP P N B horFn good)
    (n : ℕ) (l : Ordered.Offers) :
    Measurable ((priceFamilyP N B (α : ℝ) horFn W g slackCap siteCap cell good).sample n l).steps := by
  let T : ℝ := horFn n
  let R := ((priceFamilyP N B (α : ℝ) horFn W g slackCap siteCap cell good).sample n l).reach
  have hR : Measurable R := reach_measP hMC hGP n l
  let E (i : ℚ × ℚ × ℤ × ℕ) : Set Ω :=
    {_ω | 0 ≤ (i.1:ℝ) ∧ (i.1:ℝ) ≤ (i.2.1:ℝ) ∧ (i.2.1:ℝ) ≤ T} ∩
    ({ω | |(i.2.2.1:ℝ)| ≤ R ω + 5} ∩
    {ω | ω ∈ good ∧ chain (N ω) (i.1:ℝ).toNNReal (i.2.2.2+1) i.2.2.1
      (Ioc (i.1:ℝ).toNNReal (i.2.1:ℝ).toNNReal)})
  have hE (i) : MeasurableSet (E i) := (MeasurableSet.const _).inter
    ((measurableSet_le measurable_const (hR.add_const 5)).inter
      (chain_event_meas hMC.1.1 hGP.1 (fun ω hω => (hGP.2.2.1 ω hω).1) _ _ _ _))
  have he : ((priceFamilyP N B (α : ℝ) horFn W g slackCap siteCap cell good).sample n l).steps = fun ω =>
      if ω ∈ good then sSup {x : ℝ | ∃ i, ω ∈ E i ∧ x = ((i.2.2.2+1 : ℕ) : ℝ)} else 0 := by
    funext ω
    change (if ω ∈ good then stepsVal (N ω) (B ω) T.toNNReal T l else 0) = _
    split_ifs with hω
    · have hRω : R ω = reachVal (N ω) (B ω) T.toNNReal T l := ite_eq_left hω
      unfold stepsVal
      refine congrArg sSup (Set.ext fun x => ?_)
      constructor
      · rintro ⟨a, b, y, k, h1, h2, h3, h4, h5, h6⟩
        exact ⟨(a, b, y, k), ⟨⟨h1, h2, h3⟩, by simpa only [mem_ofPred_eq, hRω] using h4, hω, h5⟩, h6⟩
      · rintro ⟨⟨a, b, y, k⟩, ⟨⟨h1, h2, h3⟩, h4, _, h5⟩, h6⟩
        exact ⟨a, b, y, k, h1, h2, h3, by simpa only [mem_ofPred_eq, hRω] using h4, h5, h6⟩
    · rfl
  rw [he]
  exact Measurable.ite hGP.1 (sSup_index_meas hE _) measurable_const

lemma capped_nonnegP (n : ℕ) (l : Ordered.Offers) (L : ℝ) (o : Cut) (ω : Ω) (hL : 0 < L) :
    0 ≤ ((priceFamilyP N B (α : ℝ) horFn W g slackCap siteCap cell good).sample n l).capped L o ω := by
  simp only [priceFamilyP]
  split_ifs
  · exact integral_nonneg fun _ => PriceTable.cappedInt_nonneg hL
  · exact le_rfl

lemma capped_capP (n : ℕ) (l : Ordered.Offers) (L : ℝ) (o : Cut) (ω : Ω) (hL : 0 < L) :
    ((priceFamilyP N B (α : ℝ) horFn W g slackCap siteCap cell good).sample n l).capped L o ω ≤ 4*L^2 := by
  simp only [priceFamilyP]
  split_ifs
  · exact PriceTable.cappedInt_integral_le hL _
  · positivity

omit [IsProbabilityMeasure P] in
lemma capped_leP (hGP : GoodSetP P N B horFn good) (n : ℕ) (l : Ordered.Offers)
    (L : ℝ) (o : Cut) (ω : Ω) (hL : 0 < L) (hhor_n : 0 ≤ horFn n) :
    ((priceFamilyP N B (α : ℝ) horFn W g slackCap siteCap cell good).sample n l).capped L o ω ≤
      ((priceFamilyP N B (α : ℝ) horFn W g slackCap siteCap cell good).sample n l).price o ω := by
  simp only [priceFamilyP]
  split_ifs with hω
  · have h0 : (0:ℝ) ≤ horFn n := hhor_n
    have hn := hGP.2.2.1 ω hω
    exact integral_mono_of_nonneg (.of_forall fun _ => cappedInt_nonneg hL)
      (priceInt_integrable hn _ _ (Real.coe_toNNReal _ h0) h0)
      (.of_forall fun _ => cappedInt_le)
  · exact le_rfl

lemma meeting_boundsP (n : ℕ) (l : Ordered.Offers) (o : Cut) (ω : Ω) :
    0 ≤ ((priceFamilyP N B (α : ℝ) horFn W g slackCap siteCap cell good).sample n l).meeting o ω ∧
      ((priceFamilyP N B (α : ℝ) horFn W g slackCap siteCap cell good).sample n l).meeting o ω ≤ 2 := by
  change (if ω ∈ good then PriceSample.meetCount (N ω) (B ω) _ _ l o else (0 : ℝ)) ≥ 0 ∧
    (if ω ∈ good then PriceSample.meetCount (N ω) (B ω) _ _ l o else (0 : ℝ)) ≤ 2
  by_cases hw : ω ∈ good
  · simp only [hw, ite_true]
    unfold PriceSample.meetCount
    constructor <;> (split_ifs <;> norm_num)
  · simp [hw]

lemma sizesP (n : ℕ) (l : Ordered.Offers) :
    ∀ ω, 0 ≤ ((priceFamilyP N B (α : ℝ) horFn W g slackCap siteCap cell good).sample n l).reach ω ∧
      0 ≤ ((priceFamilyP N B (α : ℝ) horFn W g slackCap siteCap cell good).sample n l).steps ω := by
  intro ω
  simp only [priceFamilyP]
  split
  · constructor
    · apply Real.sSup_nonneg
      rintro r ⟨q, x, st, _, _, _, _, rfl⟩
      exact abs_nonneg _
    · apply Real.sSup_nonneg
      rintro r ⟨sR, tR, x, k, _, _, _, _, _, rfl⟩
      positivity
  · exact ⟨le_rfl, le_rfl⟩

section CountedSec

open TetrominoDeposition.Shells TetrominoDeposition.Shells.Diameter
open TetrominoDeposition.Shells.CuttingPlanarity (cutting)

def countedCandP (N : Ω → Counts) (B : Ω → Bits) (_hor : Time) (horReal : ℝ)
    (l : Ordered.Offers) (ellS ellX cell : ℝ) (i x : ℤ) (S : Set Ω) (rA rB : Ω → ℝ)
    (tQ : ℚ) (k : Fin l.size) (x' : ℤ) (i1 i2 : Script) : Set Ω :=
  {ω | ω ∈ S} ∩
  ({_ω | cell * (i : ℝ) ≤ (tQ : ℝ) ∧ (tQ : ℝ) < cell * ((i : ℝ) + 1) ∧ 0 < (tQ : ℝ) ∧ (tQ : ℝ) < horReal} ∩
  ({_ω | |(x : ℝ) - (x' : ℝ)| ≤ ellX} ∩
  ({ω | axPair (N ω) (B ω) ∈ readSet (topL horReal) botL i1} ∩
  ({ω | axPair (N ω) (B ω) ∈ readSet (topL horReal) botL i2} ∩
  ({ω | l.site k = (readHistory (topL horReal) botL i1 (axPair (N ω) (B ω))).start} ∩
  ({ω | (readHistory (topL horReal) botL i2 (axPair (N ω) (B ω))).start = l.j} ∩
  ({ω | (readHistory (topL horReal) botL i1 (axPair (N ω) (B ω))).site (layL horReal tQ) = x} ∩
  ({ω | (readHistory (topL horReal) botL i2 (axPair (N ω) (B ω))).site (layL horReal tQ) = x'} ∩
  ({ω | axPair (N ω) (B ω) ∉ eqInWindow (topL horReal) (layL horReal tQ) botL i1 i2} ∩
  ({ω | rA ω - (l.offer k + ((readHistory (topL horReal) botL i1 (axPair (N ω) (B ω))).reward : ℝ)) ≤ ellS} ∩
  ({ω | rB ω - ((readHistory (topL horReal) botL i2 (axPair (N ω) (B ω))).reward : ℝ) ≤ ellS})))))))))))

lemma countedCandP_meas {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : unitInterval} {N : Ω → Counts} {B : Ω → Bits}
    (hMC : MarkedClocks α P N B) (hor : Time) (horReal : ℝ)
    (l : Ordered.Offers) (ellS ellX cell : ℝ) (i x : ℤ) (S : Set Ω) (hS : MeasurableSet S)
    (rA rB : Ω → ℝ) (hrA : Measurable rA) (hrB : Measurable rB)
    (tQ : ℚ) (k : Fin l.size) (x' : ℤ) (i1 i2 : Script) :
    MeasurableSet (countedCandP N B hor horReal l ellS ellX cell i x S rA rB tQ k x' i1 i2) := by
  have hax := axPair_meas hMC
  have hst1 : Measurable (fun ω => (readHistory (topL horReal) botL i1 (axPair (N ω) (B ω))).start) :=
    (read_start _ _ _).comp hax
  have hst2 : Measurable (fun ω => (readHistory (topL horReal) botL i2 (axPair (N ω) (B ω))).start) :=
    (read_start _ _ _).comp hax
  have hs1 : Measurable (fun ω => (readHistory (topL horReal) botL i1 (axPair (N ω) (B ω))).site (layL horReal tQ)) :=
    (read_site _ _ i1 (layer_const (layL horReal tQ))).comp hax
  have hs2 : Measurable (fun ω => (readHistory (topL horReal) botL i2 (axPair (N ω) (B ω))).site (layL horReal tQ)) :=
    (read_site _ _ i2 (layer_const (layL horReal tQ))).comp hax
  have hint : Measurable (fun z : ℤ => (z : ℝ)) := measurable_of_countable _
  have hrew1 : Measurable (fun ω =>
      ((readHistory (topL horReal) botL i1 (axPair (N ω) (B ω))).reward : ℝ)) :=
    hint.comp ((read_reward _ _ _).comp hax)
  have hrew2 : Measurable (fun ω =>
      ((readHistory (topL horReal) botL i2 (axPair (N ω) (B ω))).reward : ℝ)) :=
    hint.comp ((read_reward _ _ _).comp hax)
  unfold countedCandP
  refine MeasurableSet.inter hS (MeasurableSet.inter (test_const _) (MeasurableSet.inter (test_const _) ?_))
  refine MeasurableSet.inter ((readSet_meas _ _ i1).preimage hax) ?_
  refine MeasurableSet.inter ((readSet_meas _ _ i2).preimage hax) ?_
  refine MeasurableSet.inter (measurableSet_eq_fun measurable_const hst1) ?_
  refine MeasurableSet.inter (measurableSet_eq_fun hst2 measurable_const) ?_
  refine MeasurableSet.inter (measurableSet_eq_fun hs1 measurable_const) ?_
  refine MeasurableSet.inter (measurableSet_eq_fun hs2 measurable_const) ?_
  refine MeasurableSet.inter ((eqInWindow_meas _ _ _ i1 i2).compl.preimage hax) ?_
  exact (measurableSet_le (hrA.sub (measurable_const.add hrew1)) measurable_const).inter
    (measurableSet_le (hrB.sub hrew2) measurable_const)

lemma countedAtP_sec_meas {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : unitInterval} {N : Ω → Counts} {B : Ω → Bits}
    (hMC : MarkedClocks α P N B) (hor : Time) (horReal : ℝ)
    (l : Ordered.Offers) (ellS ellX cell : ℝ) (i x : ℤ)
    {S : Set Ω} (hS : MeasurableSet S) (hg : ∀ ω ∈ S, Graphical.good (N ω)) :
    MeasurableSet {ω | ω ∈ S ∧ countedAtP (N ω) (B ω) hor horReal ellS ellX cell l i x} := by
  have hN : Measurable N := hMC.1.1
  have hB : Measurable B := hMC.2.1
  let rA : Ω → ℝ := (WbMeas.mABotW hN hB hor l hS hg).valR
  let rB : Ω → ℝ := (WbMeas.mJBotW hN hB hor l hS hg).valR
  have hrA : Measurable rA := (WbMeas.mABotW hN hB hor l hS hg).val_meas
  have hrB : Measurable rB := (WbMeas.mJBotW hN hB hor l hS hg).val_meas
  have hrAeq (ω : Ω) (hωS : ω ∈ S) : PriceSample.mAVal (N ω) (B ω) hor l = rA ω :=
    (WbMeas.mABotW hN hB hor l hS hg).val_eq ω hωS
  have hrBeq (ω : Ω) (hωS : ω ∈ S) : PriceSample.mJVal (N ω) (B ω) hor l = rB ω :=
    (WbMeas.mJBotW hN hB hor l hS hg).val_eq ω hωS
  have heq : {ω | ω ∈ S ∧ countedAtP (N ω) (B ω) hor horReal ellS ellX cell l i x} =
      ⋃ tQ : ℚ, ⋃ k : Fin l.size, ⋃ x' : ℤ, ⋃ i1 : Script, ⋃ i2 : Script,
        countedCandP N B hor horReal l ellS ellX cell i x S rA rB tQ k x' i1 i2 := by
    ext ω
    constructor
    · intro h
      obtain ⟨hωS, tQ, ht1, ht2, ht3, ht4, k, p, q, x', hAcP, hAcQ,
        hstP, hstQ, hsP, hsQ, hdist, hApart, hsl1, hsl2⟩ := h
      have hXreg : RegularAxis (axPair (N ω) (B ω)) := regularAxis_axPair (hg ω hωS) (B ω)
      obtain ⟨i1, hi1, he1⟩ := (readHistory_iff (p := p) (a := topL horReal) (b := botL) hXreg).mp hAcP
      obtain ⟨i2, hi2, he2⟩ := (readHistory_iff (p := q) (a := topL horReal) (b := botL) hXreg).mp hAcQ
      have hAp' : ((readHistory (topL horReal) botL i1 (axPair (N ω) (B ω))).restrict (topL horReal) (layL horReal tQ)).Apart
          ((readHistory (topL horReal) botL i2 (axPair (N ω) (B ω))).restrict (topL horReal) (layL horReal tQ)) none := by
        rw [he1, he2]
        exact hApart
      have hnotE := (apart_iff hXreg hi1 hi2
        (isLayer_before (-horReal)) (isLayer_before (-(horReal - (tQ : ℝ)))) (isLayer_before (0 : ℝ))
        ((before_le_before_iff _ _).mpr (by linarith))
        ((before_le_before_iff _ _).mpr (by linarith))).mp hAp'
      apply Set.mem_iUnion.mpr; refine ⟨tQ, ?_⟩
      apply Set.mem_iUnion.mpr; refine ⟨k, ?_⟩
      apply Set.mem_iUnion.mpr; refine ⟨x', ?_⟩
      apply Set.mem_iUnion.mpr; refine ⟨i1, ?_⟩
      apply Set.mem_iUnion.mpr; refine ⟨i2, ?_⟩
      have e6 : l.site k = (readHistory (topL horReal) botL i1 (axPair (N ω) (B ω))).start := by
        rw [he1]; exact hstP
      have e7 : (readHistory (topL horReal) botL i2 (axPair (N ω) (B ω))).start = l.j := by
        rw [he2]; exact hstQ
      have e8 : (readHistory (topL horReal) botL i1 (axPair (N ω) (B ω))).site (layL horReal tQ) = x := by
        rw [he1]; exact hsP
      have e9 : (readHistory (topL horReal) botL i2 (axPair (N ω) (B ω))).site (layL horReal tQ) = x' := by
        rw [he2]; exact hsQ
      have e11 : rA ω - (l.offer k + ((readHistory (topL horReal) botL i1 (axPair (N ω) (B ω))).reward : ℝ)) ≤ ellS := by
        rw [← hrAeq ω hωS, he1]; exact hsl1
      have e12 : rB ω - ((readHistory (topL horReal) botL i2 (axPair (N ω) (B ω))).reward : ℝ) ≤ ellS := by
        rw [← hrBeq ω hωS, he2]; exact hsl2
      exact ⟨hωS, ⟨ht1, ht2, ht3, ht4⟩, hdist, hi1, hi2, e6, e7, e8, e9, hnotE, e11, e12⟩
    · intro h
      simp only [Set.mem_iUnion] at h
      obtain ⟨tQ, k, x', i1, i2, hc⟩ := h
      have c1 : ω ∈ S := hc.1
      have c2 : cell * (i : ℝ) ≤ (tQ : ℝ) ∧ (tQ : ℝ) < cell * ((i : ℝ) + 1) ∧ 0 < (tQ : ℝ) ∧ (tQ : ℝ) < horReal := hc.2.1
      have c3 : |(x : ℝ) - (x' : ℝ)| ≤ ellX := hc.2.2.1
      have c4 : axPair (N ω) (B ω) ∈ readSet (topL horReal) botL i1 := hc.2.2.2.1
      have c5 : axPair (N ω) (B ω) ∈ readSet (topL horReal) botL i2 := hc.2.2.2.2.1
      have c6 : l.site k = (readHistory (topL horReal) botL i1 (axPair (N ω) (B ω))).start := hc.2.2.2.2.2.1
      have c7 : (readHistory (topL horReal) botL i2 (axPair (N ω) (B ω))).start = l.j := hc.2.2.2.2.2.2.1
      have c8 : (readHistory (topL horReal) botL i1 (axPair (N ω) (B ω))).site (layL horReal tQ) = x := hc.2.2.2.2.2.2.2.1
      have c9 : (readHistory (topL horReal) botL i2 (axPair (N ω) (B ω))).site (layL horReal tQ) = x' := hc.2.2.2.2.2.2.2.2.1
      have c10 : axPair (N ω) (B ω) ∉ eqInWindow (topL horReal) (layL horReal tQ) botL i1 i2 := hc.2.2.2.2.2.2.2.2.2.1
      have c11 : rA ω - (l.offer k + ((readHistory (topL horReal) botL i1 (axPair (N ω) (B ω))).reward : ℝ)) ≤ ellS := hc.2.2.2.2.2.2.2.2.2.2.1
      have c12 : rB ω - ((readHistory (topL horReal) botL i2 (axPair (N ω) (B ω))).reward : ℝ) ≤ ellS := hc.2.2.2.2.2.2.2.2.2.2.2
      have hωS : ω ∈ S := c1
      have hXreg : RegularAxis (axPair (N ω) (B ω)) := regularAxis_axPair (hg ω hωS) (B ω)
      refine ⟨hωS, tQ, c2.1, c2.2.1, c2.2.2.1, c2.2.2.2, k,
        readHistory (topL horReal) botL i1 (axPair (N ω) (B ω)),
        readHistory (topL horReal) botL i2 (axPair (N ω) (B ω)), x', ?_⟩
      refine ⟨readHistory_valid hXreg c4, readHistory_valid hXreg c5, c6, c7, c8, c9, c3, ?_, ?_, ?_⟩
      · apply (apart_iff hXreg c4 c5
          (isLayer_before (-horReal)) (isLayer_before (-(horReal - (tQ : ℝ)))) (isLayer_before (0 : ℝ))
          ((before_le_before_iff _ _).mpr (by linarith [c2.2.2.1]))
          ((before_le_before_iff _ _).mpr (by linarith [c2.2.2.2]))).mpr
        exact c10
      · rw [hrAeq ω hωS]; exact c11
      · rw [hrBeq ω hωS]; exact c12
  rw [heq]
  apply MeasurableSet.iUnion; intro tQ
  apply MeasurableSet.iUnion; intro k
  apply MeasurableSet.iUnion; intro x'
  apply MeasurableSet.iUnion; intro i1
  apply MeasurableSet.iUnion; intro i2
  exact countedCandP_meas hMC hor horReal l ellS ellX cell i x S hS rA rB hrA hrB tQ k x' i1 i2

lemma counted_measP {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : unitInterval} {N : Ω → Counts} {B : Ω → Bits}
    (hMC : MarkedClocks α P N B) (hor : Time) (horReal : ℝ)
    (l : Ordered.Offers) (ellS ellX cell : ℝ)
    {S : Set Ω} (hS : MeasurableSet S) (hg : ∀ ω ∈ S, Graphical.good (N ω)) :
    MeasurableSet {z : (ℤ × ℤ) × Ω |
      z.2 ∈ S ∧ countedAtP (N z.2) (B z.2) hor horReal ellS ellX cell l z.1.1 z.1.2} := by
  let A : ℤ → ℤ → Set Ω := fun i x =>
    {ω | ω ∈ S ∧ countedAtP (N ω) (B ω) hor horReal ellS ellX cell l i x}
  have hA (i x : ℤ) : MeasurableSet (A i x) := countedAtP_sec_meas hMC hor horReal l ellS ellX cell i x hS hg
  have heq : {z : (ℤ × ℤ) × Ω |
      z.2 ∈ S ∧ countedAtP (N z.2) (B z.2) hor horReal ellS ellX cell l z.1.1 z.1.2} =
      ⋃ i : ℤ, ⋃ x : ℤ, ({(i, x)} : Set (ℤ × ℤ)) ×ˢ A i x := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
    constructor
    · intro h
      refine ⟨z.1.1, z.1.2, ?_, h⟩
      exact Prod.ext rfl rfl
    · rintro ⟨i, x, hzx, hmem⟩
      have hi : z.1.1 = i := congrArg Prod.fst hzx
      have hx : z.1.2 = x := congrArg Prod.snd hzx
      subst i
      subst x
      exact hmem
  rw [heq]
  apply MeasurableSet.iUnion; intro i
  apply MeasurableSet.iUnion; intro x
  exact (measurableSet_singleton (i, x)).prod (hA i x)

end CountedSec

omit [IsProbabilityMeasure P] in
lemma regularP (hMC : MarkedClocks α P N B) (hGP : GoodSetP P N B horFn good)
    (hhorAll : ∀ m, 0 ≤ horFn m) (n : ℕ) (l : Ordered.Offers) :
    ((priceFamilyP N B (α : ℝ) horFn W g slackCap siteCap cell good).sample n l).Regular := by
  let s := (priceFamilyP N B (α : ℝ) horFn W g slackCap siteCap cell good).sample n l
  let horReal : ℝ := horFn n
  let hor : Time := horReal.toNNReal
  have hN : Measurable N := hMC.1.1
  have hB : Measurable B := hMC.2.1
  have hSgood : MeasurableSet good := hGP.1
  have hg : ∀ ω ∈ good, Graphical.good (N ω) := hGP.2.2.1
  have hprice : Measurable (Function.uncurry s.price) := price_measP hMC hGP n l (hhorAll n)
  have hcapped : ∀ L, Measurable (Function.uncurry (s.capped L)) :=
    fun L => capped_measP hMC hGP n l L (hhorAll n)
  have hmeeting : Measurable (Function.uncurry s.meeting) := meeting_measP hMC hGP n l (hhorAll n)
  have hmeets : MeasurableSet s.meets := by
    exact PriceTable.meets_meas hN hB horReal l hSgood hg
  have hcounted : ∀ D, MeasurableSet (s.counted D) :=
    fun D => counted_measP hMC hor horReal l (slackCap n D) (siteCap n D) cell hSgood hg
  have hreach : Measurable s.reach := reach_measP hMC hGP n l
  have hsteps : Measurable s.steps := steps_measP hMC hGP n l
  have hmnonneg : ∀ o ω, 0 ≤ s.meeting o ω := fun o ω => (meeting_boundsP n l o ω).1
  have hcnonneg : ∀ L o ω, 0 < L → 0 ≤ s.capped L o ω :=
    fun L o ω hL => capped_nonnegP n l L o ω hL
  have hcle : ∀ L o ω, 0 < L → s.capped L o ω ≤ s.price o ω :=
    fun L o ω hL => capped_leP hGP n l L o ω hL (hhorAll n)
  have hccap : ∀ L o ω, 0 < L → s.capped L o ω ≤ 4 * L ^ 2 :=
    fun L o ω hL => capped_capP n l L o ω hL
  have hsizes : ∀ ω, 0 ≤ s.reach ω ∧ 0 ≤ s.steps ω := sizesP n l
  exact ⟨hprice, hcapped, hmeeting, hmeets, hcounted, hreach, hsteps, hmnonneg,
    hcnonneg, hcle, hccap, hsizes⟩

end D1

end TetrominoDeposition.Exchange
