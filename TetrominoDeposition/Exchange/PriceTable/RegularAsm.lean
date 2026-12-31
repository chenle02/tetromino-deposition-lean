/-
Le Chen. Full Sample.Regular of the physical sample from the named open R2
measurability proposition; the other eleven fields are unconditional.
-/
module

public import TetrominoDeposition.Exchange.PriceTable.MeetingReg
public import TetrominoDeposition.Exchange.PriceTable.CountedMeas
public import TetrominoDeposition.Exchange.PriceTable.EasyReg

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceTable

open Graphical Cell

lemma insEvent_good_meas_of_parts {Ω : Type*} [MeasurableSpace Ω]
    {N : Ω → Counts} {B : Ω → Bits} {hor : Time} {horReal : ℝ} {l : Ordered.Offers}
    {good : Set Ω} (hMCN : Measurable N) (hMCB : Measurable B)
    (hSgood : MeasurableSet good) (hg : ∀ ω ∈ good, Graphical.good (N ω))
    (horReal_pos : 0 ≤ horReal) (hhor : (hor : ℝ) = horReal)
    (hD1m : MeasurableSet (MeetingR.insR1Domain hor horReal N good))
    (zf : (Cut × Ω) → ℤ) (hzf : Measurable zf)
    (hR2z : MeasurableSet {p : Cut × Ω | p ∈ MeetingR.insR2Domain hor horReal N good ∧
      PriceSample.insEvent (N p.2) (B p.2) hor horReal l p.1 (zf p)}) :
    MeasurableSet {p : Cut × Ω | p.2 ∈ good ∧
      PriceSample.insEvent (N p.2) (B p.2) hor horReal l p.1 (zf p)} := by
  have hD0m := MeetingR.insR0Domain_meas hSgood horReal
  have hE0 : MeasurableSet {p : Cut × Ω |
      p ∈ MeetingR.insR0Domain horReal good ∧
      PriceSample.insEvent (N p.2) (B p.2) hor horReal l p.1 (zf p)} :=
    MeetingR.insEvent_zf_meas_R0 (good := good) (S := MeetingR.insR0Domain horReal good)
      (l := l) hMCN hMCB hD0m (fun x hx => hg x.2 hx.1) (fun x hx => hx.2) zf hzf
  have hE1 : MeasurableSet {p : Cut × Ω |
      p ∈ MeetingR.insR1Domain hor horReal N good ∧
      PriceSample.insEvent (N p.2) (B p.2) hor horReal l p.1 (zf p)} := by
    have h := InsR1.insEvent_zf_meas_on_S
      (X := Cut × Ω) (Ncl := fun p : Cut × Ω => N p.2) (Bcl := fun p : Cut × Ω => B p.2)
      (ofn := fun p : Cut × Ω => p.1) (hor := hor) (horReal := horReal) (l := l)
      (S := MeetingR.insR1Domain hor horReal N good)
      (hMCN.comp measurable_snd) (hMCB.comp measurable_snd) horReal_pos hhor
      measurable_fst hD1m
      (fun x hx => hg x.2 hx.1) (fun x hx => hx.2.1) (fun x hx => hx.2.2.1)
      (fun x hx a => hx.2.2.2 a) zf hzf
    exact h
  have heq : {p : Cut × Ω | p.2 ∈ good ∧
      PriceSample.insEvent (N p.2) (B p.2) hor horReal l p.1 (zf p)} =
      ({p : Cut × Ω | p ∈ MeetingR.insR0Domain horReal good ∧
          PriceSample.insEvent (N p.2) (B p.2) hor horReal l p.1 (zf p)} ∪
        {p : Cut × Ω | p ∈ MeetingR.insR1Domain hor horReal N good ∧
          PriceSample.insEvent (N p.2) (B p.2) hor horReal l p.1 (zf p)}) ∪
      {p : Cut × Ω | p ∈ MeetingR.insR2Domain hor horReal N good ∧
          PriceSample.insEvent (N p.2) (B p.2) hor horReal l p.1 (zf p)} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
      MeetingR.insR0Domain, MeetingR.insR1Domain, MeetingR.insR2Domain]
    tauto
  rw [heq]
  exact (hE0.union hE1).union hR2z

lemma meeting_meas_of_R2 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : unitInterval} {N : Ω → Counts} {B : Ω → Bits}
    {W : ℕ → ℝ} {ζ g : ℝ} {good : Set Ω}
    (hMC : MarkedClocks α P N B) (hGood : GoodSet P N B ζ good) (n : ℕ) (l : Ordered.Offers)
    (hR2 : MeetingR.MeetingR2Open N B (((n : ℝ) ^ (1 + ζ)).toNNReal) ((n : ℝ) ^ (1 + ζ)) l good) :
    Measurable (Function.uncurry ((priceFamily N B (α : ℝ) W ζ g good).sample n l).meeting) := by
  have hN : Measurable N := hMC.1.1
  have hB : Measurable B := hMC.2.1
  have hSgood : MeasurableSet good := hGood.1
  have hg : ∀ ω ∈ good, Graphical.good (N ω) := hGood.2.2.1
  let horReal : ℝ := (n : ℝ) ^ (1 + ζ)
  let hor : Time := horReal.toNNReal
  have hhr0 : 0 ≤ horReal := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hhor : (hor : ℝ) = horReal := Real.coe_toNNReal _ hhr0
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
      ((priceFamily N B (α : ℝ) W ζ g good).sample n l).meeting o ω =
        if ω ∈ good then PriceSample.meetCount (N ω) (B ω) hor horReal l o else 0 := by
    rfl
  have hfn : Function.uncurry ((priceFamily N B (α : ℝ) W ζ g good).sample n l).meeting =
      (fun p : Cut × Ω => E0.indicator (fun _ => (1:ℝ)) p + E1.indicator (fun _ => (1:ℝ)) p) := by
    funext p
    show ((priceFamily N B (α : ℝ) W ζ g good).sample n l).meeting p.1 p.2 = _
    rw [hm_val]
    by_cases hp : p.2 ∈ good <;> by_cases h0 : PriceSample.insEvent (N p.2) (B p.2) hor horReal l p.1 p.1.2 <;>
      by_cases h1 : PriceSample.insEvent (N p.2) (B p.2) hor horReal l p.1 (p.1.2 + 1) <;>
      simp [PriceSample.meetCount, E0, E1, Set.indicator, hp, h0, h1, horReal, hor] at *
  rw [hfn]
  exact (Measurable.indicator measurable_const hE0m).add
    (Measurable.indicator measurable_const hE1m)

lemma regular_of_R2 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : unitInterval} {N : Ω → Counts} {B : Ω → Bits}
    {W : ℕ → ℝ} {ζ g : ℝ} {good : Set Ω}
    (hMC : MarkedClocks α P N B) (hGood : GoodSet P N B ζ good) (n : ℕ) (l : Ordered.Offers)
    (hR2 : MeetingR.MeetingR2Open N B (((n : ℝ) ^ (1 + ζ)).toNNReal) ((n : ℝ) ^ (1 + ζ)) l good) :
    ((priceFamily N B (α : ℝ) W ζ g good).sample n l).Regular := by
  let s := (priceFamily N B (α : ℝ) W ζ g good).sample n l
  let horReal : ℝ := (n : ℝ) ^ (1 + ζ)
  let hor : Time := horReal.toNNReal
  have hN : Measurable N := hMC.1.1
  have hB : Measurable B := hMC.2.1
  have hSgood : MeasurableSet good := hGood.1
  have hg : ∀ ω ∈ good, Graphical.good (N ω) := hGood.2.2.1
  have hprice : Measurable (Function.uncurry s.price) := price_meas_reg hMC hGood n l
  have hcapped : ∀ L, Measurable (Function.uncurry (s.capped L)) :=
    fun L => capped_meas_reg hMC hGood n l L
  have hmeeting : Measurable (Function.uncurry s.meeting) := meeting_meas_of_R2 hMC hGood n l hR2
  have hmeets : MeasurableSet s.meets := by
    exact meets_meas hN hB horReal l hSgood hg
  have hcounted : ∀ D, MeasurableSet (s.counted D) :=
    fun D => counted_meas hMC hor horReal l D hSgood hg
  have hreach : Measurable s.reach := reach_meas_reg hMC hGood n l
  have hsteps : Measurable s.steps := steps_meas_reg hMC hGood n l
  have hmnonneg : ∀ o ω, 0 ≤ s.meeting o ω := meeting_nonneg_reg N B (α : ℝ) W ζ g good n l
  have hcnonneg : ∀ L o ω, 0 < L → 0 ≤ s.capped L o ω :=
    fun L o ω hL => capped_nonneg_reg (N := N) (B := B) (α := (α : ℝ)) (W := W)
      (ζ := ζ) (g := g) (good := good) n l L o ω hL
  have hcle : ∀ L o ω, 0 < L → s.capped L o ω ≤ s.price o ω :=
    fun L o ω hL => capped_le_reg (α := (α : ℝ)) (W := W) hGood n l L o ω hL
  have hccap : ∀ L o ω, 0 < L → s.capped L o ω ≤ 4 * L ^ 2 :=
    fun L o ω hL => capped_cap_reg (N := N) (B := B) (α := (α : ℝ)) (W := W)
      (ζ := ζ) (g := g) (good := good) n l L o ω hL
  have hsizes : ∀ ω, 0 ≤ s.reach ω ∧ 0 ≤ s.steps ω := sizes_reg N B (α : ℝ) W ζ g good n l
  exact ⟨hprice, hcapped, hmeeting, hmeets, hcounted, hreach, hsteps, hmnonneg,
    hcnonneg, hcle, hccap, hsizes⟩

end TetrominoDeposition.Exchange.PriceTable
