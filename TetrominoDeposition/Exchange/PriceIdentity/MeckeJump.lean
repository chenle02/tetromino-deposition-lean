module
public import TetrominoDeposition.Exchange.PriceIdentity.CutByLength
public import TetrominoDeposition.Exchange.PriceIdentity.RelJumpModels
public import TetrominoDeposition.Exchange.PriceIdentity.InsertJump
public import TetrominoDeposition.Exchange.PriceIdentity.Telescope
public import TetrominoDeposition.Exchange.PriceIdentity.SitePoint
public import TetrominoDeposition.Exchange.PriceIdentity.JumpBoxSq
public import TetrominoDeposition.Exchange.PriceIdentity.CoresBridge
public import TetrominoDeposition.Exchange.PriceIdentity.TotalWinCount
public import TetrominoDeposition.Exchange.PriceIdentity.MeckePerTag

@[expose] public section
noncomputable section
universe u
open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical
namespace TetrominoDeposition.Exchange.PriceIdentity
open Graphical Cell PriceTable

def G_dom (hor : Time) : Set (ClockField × Time) :=
  {x | 0 < (x.2 : ℝ) ∧ (x.2 : ℝ) ≤ (hor : ℝ) ∧ good (countsOf x.1)}

def gBotM (hor : Time) (l : Ordered.Offers) (bp : ℝ) :
    RWbMeas (G_dom hor)
      (fun x : ClockField × Time => gBot (countsOf x.1) (bitsOf hor x.1) x.2 hor l bp) := by
  have hN : Measurable (fun x : ClockField × Time => countsOf x.1) := countsOf_meas.comp measurable_fst
  have hB : Measurable (fun x : ClockField × Time => bitsOf hor x.1) := (bitsOf_meas hor).comp measurable_fst
  have hr : Measurable (fun x : ClockField × Time => (x.2 : ℝ)) := by fun_prop
  have hg : ∀ x ∈ G_dom hor, good (countsOf x.1) := fun x hx => hx.2.2
  have hp : ∀ x ∈ G_dom hor, 0 < (x.2 : ℝ) := fun x hx => hx.1
  have hrle : ∀ x ∈ G_dom hor, (x.2 : ℝ) ≤ (hor : ℝ) := fun x hx => hx.2.1
  have m := RelJM.gBotRW (G := G_dom hor) (Nf := fun x : ClockField × Time => countsOf x.1)
    (Bf := fun x : ClockField × Time => bitsOf hor x.1) (rfun := fun x : ClockField × Time => (x.2 : ℝ))
    hN hB hr hg hp (hor := hor) (horReal := (hor : ℝ)) rfl hor.coe_nonneg hrle l bp
  apply m.congr
  intro x _
  simp only [Real.toNNReal_coe]

def gLeftBotM (hor : Time) (l : Ordered.Offers) (bp : ℝ) (a : ℤ) :
    RWbMeas (G_dom hor)
      (fun x : ClockField × Time =>
        BelowMeas.gLeftBot (countsOf x.1) (bitsOf hor x.1) x.2 a hor l bp) := by
  have hN : Measurable (fun x : ClockField × Time => countsOf x.1) := countsOf_meas.comp measurable_fst
  have hB : Measurable (fun x : ClockField × Time => bitsOf hor x.1) := (bitsOf_meas hor).comp measurable_fst
  have hr : Measurable (fun x : ClockField × Time => (x.2 : ℝ)) := by fun_prop
  have hg : ∀ x ∈ G_dom hor, good (countsOf x.1) := fun x hx => hx.2.2
  have hp : ∀ x ∈ G_dom hor, 0 < (x.2 : ℝ) := fun x hx => hx.1
  have hrle : ∀ x ∈ G_dom hor, (x.2 : ℝ) ≤ (hor : ℝ) := fun x hx => hx.2.1
  have m := RelJM.gLeftBotRW (G := G_dom hor) (Nf := fun x : ClockField × Time => countsOf x.1)
    (Bf := fun x : ClockField × Time => bitsOf hor x.1) (rfun := fun x : ClockField × Time => (x.2 : ℝ))
    hN hB hr hg hp (hor := hor) (horReal := (hor : ℝ)) rfl hor.coe_nonneg hrle l a bp
  apply m.congr
  intro x _
  simp only [Real.toNNReal_coe]

def Dval (hor : Time) (l : Ordered.Offers) (bp : ℝ) (a : ℤ) (x : ClockField × Time) : ℝ :=
  (gBotM hor l bp).valR x - (gLeftBotM hor l bp a).valR x

lemma Dval_meas (hor : Time) (l : Ordered.Offers) (bp : ℝ) (a : ℤ) :
    Measurable (Dval hor l bp a) :=
  (gBotM hor l bp).val_meas.sub (gLeftBotM hor l bp a).val_meas

def Fpos (hor : Time) (l : Ordered.Offers) (bp : ℝ) (a : ℤ) (x : ClockField × Time) : ℝ≥0∞ :=
  ENNReal.ofReal (Dval hor l bp a x)

def Fneg (hor : Time) (l : Ordered.Offers) (bp : ℝ) (a : ℤ) (x : ClockField × Time) : ℝ≥0∞ :=
  ENNReal.ofReal (-Dval hor l bp a x)

lemma Fpos_meas (hor : Time) (l : Ordered.Offers) (bp : ℝ) (a : ℤ) :
    Measurable (Fpos hor l bp a) :=
  ENNReal.measurable_ofReal.comp (Dval_meas hor l bp a)

lemma Fneg_meas (hor : Time) (l : Ordered.Offers) (bp : ℝ) (a : ℤ) :
    Measurable (Fneg hor l bp a) :=
  ENNReal.measurable_ofReal.comp (Dval_meas hor l bp a).neg

lemma Dval_of_mem (hor : Time) (l : Ordered.Offers) (bp : ℝ) (a : ℤ) {x : ClockField × Time}
    (hx : x ∈ G_dom hor) :
    Dval hor l bp a x =
      ringJump (countsOf x.1) (bitsOf hor x.1) x.2 hor l bp a := by
  unfold Dval ringJump
  rw [← (gBotM hor l bp).val_eq x hx, ← (gLeftBotM hor l bp a).val_eq x hx]

lemma Fpos_of_mem (hor : Time) (l : Ordered.Offers) (bp : ℝ) (a : ℤ) {x : ClockField × Time}
    (hx : x ∈ G_dom hor) :
    Fpos hor l bp a x =
      ENNReal.ofReal (ringJump (countsOf x.1) (bitsOf hor x.1) x.2 hor l bp a) := by
  unfold Fpos
  rw [Dval_of_mem hor l bp a hx]

lemma Fneg_of_mem (hor : Time) (l : Ordered.Offers) (bp : ℝ) (a : ℤ) {x : ClockField × Time}
    (hx : x ∈ G_dom hor) :
    Fneg hor l bp a x =
      ENNReal.ofReal (-ringJump (countsOf x.1) (bitsOf hor x.1) x.2 hor l bp a) := by
  unfold Fneg
  rw [Dval_of_mem hor l bp a hx]

lemma Dval_fieldOf_ring {n : Counts} (hn : good n) (b : Bits) (hor : Time) (l : Ordered.Offers)
    (bp : ℝ) (a : ℤ) (m : Bool) {k : ℕ} (hk : k < fieldOf n b (a, m) hor) :
    Dval hor l bp a (fieldOf n b, point (fieldOf n b) (a, m) hor k) =
      ringJump n b (point (fieldOf n b) (a, m) hor k) hor l bp a := by
  have hk' : k < fieldOf n b (a, m) hor := hk
  have hpr := Telescope.point_ring (b := b) (hor := hor) hn.1 hk'
  have hra : ring n a (point (fieldOf n b) (a, m) hor k) := hpr.1.1
  have hle : point (fieldOf n b) (a, m) hor k ≤ hor := Telescope.point_le (b := b) (hor := hor) a m k
  have hposR : (0 : ℝ) < ((point (fieldOf n b) (a, m) hor k : Time) : ℝ) := by exact_mod_cast hra.1
  have hmem : (fieldOf n b, point (fieldOf n b) (a, m) hor k) ∈ G_dom hor := by
    refine ⟨hposR, ?_, ?_⟩
    · exact_mod_cast hle
    · show good (countsOf (fieldOf n b))
      rw [countsOf_fieldOf hn.1 b]
      exact hn
  rw [Dval_of_mem hor l bp a hmem]
  exact ringJump_decode hn.1 hle hra

lemma Dval_insertAt_eq {n : Counts} (hn : good n) (b : Bits) (hor : Time) (l : Ordered.Offers)
    (bp : ℝ) (a : ℤ) (m : Bool) {t : ℝ} (ht0 : 0 < t) (htle : t ≤ (hor : ℝ))
    (hq : ∀ y : ℤ, ¬ ring n y t.toNNReal) (hbp : bp ∉ tiePrices l) :
    Dval hor l bp a (insertAt (a, m) t.toNNReal (fieldOf n b), t.toNNReal) =
      jumpAt n b t.toNNReal hor l bp m a := by
  have hrT0 : (0 : Time) < t.toNNReal := Real.toNNReal_pos.mpr ht0
  have hrTle : t.toNNReal ≤ hor := by
    rw [← Real.coe_toNNReal t ht0.le] at htle
    exact_mod_cast htle
  have hreg' : regular (Ages.Insert.addRing a t.toNNReal n) :=
    (InsertChain.good_addRing hn hrT0 hq).1
  have hg' : good (Ages.Insert.addRing a t.toNNReal n) :=
    InsertChain.good_addRing hn hrT0 hq
  have hfield := insertAt_eq_fieldOf_gen hn.1 b a t.toNNReal m
  have hposR : (0 : ℝ) < ((t.toNNReal : Time) : ℝ) := by exact_mod_cast hrT0
  have hmem : (insertAt (a, m) t.toNNReal (fieldOf n b), t.toNNReal) ∈ G_dom hor := by
    refine ⟨hposR, ?_, ?_⟩
    · exact_mod_cast hrTle
    · show good (countsOf (insertAt (a, m) t.toNNReal (fieldOf n b)))
      rw [hfield, countsOf_fieldOf hreg' _]
      exact hg'
  rw [Dval_of_mem hor l bp a hmem]
  exact ringJump_insertAt hn hrT0 hrTle hq hbp a m


lemma aemeasurable_sum_range_enn {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Ω → ℕ} (hc : Measurable c) {f : ℕ → Ω → ℝ≥0∞} (hf : ∀ k, Measurable (f k)) :
    AEMeasurable (fun ω => ∑ k ∈ Finset.range (c ω), f k ω) μ := by
  classical
  have htsum : Measurable (fun ω => ∑' k : ℕ, if k < c ω then f k ω else 0) := by
    apply Measurable.tsum
    intro k
    exact Measurable.ite (measurableSet_lt measurable_const hc) (hf k) measurable_const
  have heq : (fun ω => ∑' k : ℕ, if k < c ω then f k ω else 0) =
      (fun ω => ∑ k ∈ Finset.range (c ω), f k ω) := by
    funext ω
    calc (∑' k : ℕ, if k < c ω then f k ω else 0)
        = ∑ k ∈ Finset.range (c ω), (if k < c ω then f k ω else 0) := by
          apply tsum_eq_sum
          intro b hb
          rw [Finset.mem_range] at hb
          exact ite_eq_right (not_lt.mpr (le_of_not_gt hb))
      _ = ∑ k ∈ Finset.range (c ω), f k ω := by
          apply Finset.sum_congr rfl
          intro k hk
          exact ite_eq_left (Finset.mem_range.mp hk)
  rw [heq] at htsum
  exact htsum.aemeasurable

def lSum {Ω : Type*} (N : Ω → Counts) (B : Ω → Bits) (hor : Time)
    (F : ClockField × Time → ℝ≥0∞) (a : ℤ) (m : Bool) (ω : Ω) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (fieldOf (N ω) (B ω) (a, m) hor),
    F (fieldOf (N ω) (B ω), point (fieldOf (N ω) (B ω)) (a, m) hor k)

def rInt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {N : Ω → Counts} {B : Ω → Bits} (hor : Time)
    (F : ClockField × Time → ℝ≥0∞) (a : ℤ) (m : Bool) : ℝ≥0∞ :=
  ∫⁻ t in Ioo (0:ℝ) ((hor : ℝ)), ∫⁻ ω,
    F (insertAt (a, m) t.toNNReal (fieldOf (N ω) (B ω)), t.toNNReal) ∂P

lemma lSum_aemeasurable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {α : unitInterval}
    {N : Ω → Counts} {B : Ω → Bits} (hMC : MarkedClocks α P N B) (hor : Time)
    {F : ClockField × Time → ℝ≥0∞} (hF : Measurable F) (a : ℤ) (m : Bool) :
    AEMeasurable (lSum N B hor F a m) P := by
  have hXm : Measurable (fun ω : Ω => fieldOf (N ω) (B ω)) := clocks_meas hMC
  have hc : Measurable (fun ω : Ω => fieldOf (N ω) (B ω) (a, m) hor) :=
    (measurable_pi_apply hor).comp ((measurable_pi_apply (a, m)).comp hXm)
  apply aemeasurable_sum_range_enn hc
  intro k
  exact hF.comp (hXm.prodMk ((point_meas (a, m) hor k).comp hXm))

lemma lSum_fpos_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Counts} {B : Ω → Bits} (hg : ∀ᵐ ω ∂P, good (N ω))
    (hor : Time) (l : Ordered.Offers) (bp : ℝ) (a : ℤ) (m : Bool) :
    ∀ᵐ ω ∂P, lSum N B hor (Fpos hor l bp a) a m ω =
      ∑ k ∈ Finset.range (fieldOf (N ω) (B ω) (a, m) hor),
        ENNReal.ofReal (ringJump (N ω) (B ω) (point (fieldOf (N ω) (B ω)) (a, m) hor k) hor l bp a) := by
  filter_upwards [hg] with ω hgn
  unfold lSum Fpos
  apply Finset.sum_congr rfl
  intro k hk
  exact congrArg ENNReal.ofReal (Dval_fieldOf_ring hgn (B ω) hor l bp a m (Finset.mem_range.mp hk))

lemma lSum_fneg_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Counts} {B : Ω → Bits} (hg : ∀ᵐ ω ∂P, good (N ω))
    (hor : Time) (l : Ordered.Offers) (bp : ℝ) (a : ℤ) (m : Bool) :
    ∀ᵐ ω ∂P, lSum N B hor (Fneg hor l bp a) a m ω =
      ∑ k ∈ Finset.range (fieldOf (N ω) (B ω) (a, m) hor),
        ENNReal.ofReal (-ringJump (N ω) (B ω) (point (fieldOf (N ω) (B ω)) (a, m) hor k) hor l bp a) := by
  filter_upwards [hg] with ω hgn
  unfold lSum Fneg
  apply Finset.sum_congr rfl
  intro k hk
  exact congrArg (fun r : ℝ => ENNReal.ofReal (-r))
    (Dval_fieldOf_ring hgn (B ω) hor l bp a m (Finset.mem_range.mp hk))

lemma rInt_inner_meas {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {α : unitInterval}
    {N : Ω → Counts} {B : Ω → Bits} (hMC : MarkedClocks α P N B) (hor : Time)
    {F : ClockField × Time → ℝ≥0∞} (hF : Measurable F) (a : ℤ) (m : Bool) :
    Measurable (fun t : ℝ => ∫⁻ ω,
      F (insertAt (a, m) t.toNNReal (fieldOf (N ω) (B ω)), t.toNNReal) ∂P) := by
  have hins : Measurable (fun z : Time × ClockField => insertAt (a, m) z.1 z.2) :=
    (Cell.insertion α Ω P N B hMC (a, m) hor).1
  have hXm : Measurable (fun ω : Ω => fieldOf (N ω) (B ω)) := clocks_meas hMC
  have harg : Measurable (fun p : ℝ × Ω => ((p.1.toNNReal : Time), fieldOf (N p.2) (B p.2))) :=
    (by fun_prop : Measurable (fun p : ℝ × Ω => (p.1.toNNReal : Time))).prodMk (hXm.comp measurable_snd)
  have hpair : Measurable (fun p : ℝ × Ω =>
      insertAt (a, m) p.1.toNNReal (fieldOf (N p.2) (B p.2))) := by
    simpa only [Function.comp_def] using hins.comp harg
  have hpairF : Measurable (fun p : ℝ × Ω =>
      F (insertAt (a, m) p.1.toNNReal (fieldOf (N p.2) (B p.2)), p.1.toNNReal)) := by
    have hm := hF.comp (hpair.prodMk (by fun_prop : Measurable (fun p : ℝ × Ω => (p.1.toNNReal : Time))))
    simpa only [Function.comp_def] using hm
  exact hpairF.lintegral_prod_right' (ν := P)

lemma mecke_F_per {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : unitInterval} {N : Ω → Counts} {B : Ω → Bits} (hMC : MarkedClocks α P N B) (hor : Time)
    {F : ClockField × Time → ℝ≥0∞} (hF : Measurable F) (a : ℤ) (m : Bool) :
    (∫⁻ ω, lSum N B hor F a m ω ∂P) = (intensity α m : ℝ≥0∞) * (rInt (N := N) (B := B) P hor F a m) := by
  have hIF := (Cell.insertion α Ω P N B hMC (a, m) hor).2 F hF
  dsimp only at hIF
  unfold lSum rInt
  rw [restrict_Ioo_eq_restrict_Ioc]
  exact hIF


lemma ins_pair_meas {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {α : unitInterval}
    {N : Ω → Counts} {B : Ω → Bits} (hMC : MarkedClocks α P N B) (hor : Time)
    (a : ℤ) (m : Bool) (t : ℝ) :
    Measurable (fun ω : Ω => (insertAt (a, m) t.toNNReal (fieldOf (N ω) (B ω)), t.toNNReal)) := by
  have hins : Measurable (fun z : Time × ClockField => insertAt (a, m) z.1 z.2) :=
    (Cell.insertion α Ω P N B hMC (a, m) hor).1
  have hXm : Measurable (fun ω : Ω => fieldOf (N ω) (B ω)) := clocks_meas hMC
  have harg : Measurable (fun ω : Ω => ((t.toNNReal : Time), fieldOf (N ω) (B ω))) :=
    measurable_const.prodMk hXm
  have h1 : Measurable (fun ω : Ω => insertAt (a, m) t.toNNReal (fieldOf (N ω) (B ω))) := by
    simpa only [Function.comp_def] using hins.comp harg
  exact h1.prodMk measurable_const

lemma rTot_F_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts} {B : Ω → Bits}
    (hMC : MarkedClocks α P N B) (hor : Time)
    (F : ℤ → ClockField × Time → ℝ≥0∞) (hF : ∀ a, Measurable (F a)) (m : Bool) :
    (∑' a : ℤ, rInt (N := N) (B := B) P hor (F a) a m) =
      ∫⁻ t in Ioo (0:ℝ) ((hor : ℝ)), ∫⁻ ω,
        (∑' a : ℤ, F a (insertAt (a, m) t.toNNReal (fieldOf (N ω) (B ω)), t.toNNReal)) ∂P := by
  classical
  unfold rInt
  rw [← lintegral_tsum (fun a =>
    (rInt_inner_meas (N := N) (B := B) hMC hor (hF a) a m).aemeasurable (μ := volume.restrict (Ioo (0:ℝ) ((hor : ℝ)))))]
  apply lintegral_congr
  intro t
  have hcomp : ∀ a : ℤ, AEMeasurable (fun ω : Ω =>
      F a (insertAt (a, m) t.toNNReal (fieldOf (N ω) (B ω)), t.toNNReal)) P := by
    intro a
    simpa only [Function.comp_def] using (hF a |>.comp (ins_pair_meas hMC hor a m t)).aemeasurable
  rw [← lintegral_tsum hcomp]

lemma rTot_pos_eq_jump {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {α : unitInterval}
    {N : Ω → Counts} {B : Ω → Bits} (hMC : MarkedClocks α P N B)
    (hg : ∀ᵐ ω ∂P, good (N ω)) (hor : Time) (l : Ordered.Offers) (bp : ℝ)
    (hbp : bp ∉ tiePrices l) (m : Bool) :
    (∑' a : ℤ, rInt (N := N) (B := B) P hor (Fpos hor l bp a) a m) =
      ∫⁻ t in Ioo (0:ℝ) ((hor : ℝ)), ∫⁻ ω,
        (∑' a : ℤ, ENNReal.ofReal (jumpAt (N ω) (B ω) t.toNNReal hor l bp m a)) ∂P := by
  rw [rTot_F_eq (N := N) (B := B) hMC hor (fun a => Fpos hor l bp a) (Fpos_meas hor l bp) m]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  apply lintegral_congr_ae
  have hq : ∀ᵐ ω ∂P, ∀ y : ℤ, ¬ ring (N ω) y t.toNNReal :=
    ae_all_iff.mpr (fun y : ℤ => Cell.quiet_at hMC.1 y t.toNNReal)
  filter_upwards [hg, hq] with ω hgn hqt
  apply tsum_congr
  intro a
  unfold Fpos
  congr 1
  exact Dval_insertAt_eq hgn (B ω) hor l bp a m ht.1 ht.2.le hqt hbp

lemma rTot_neg_eq_jump {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {α : unitInterval}
    {N : Ω → Counts} {B : Ω → Bits} (hMC : MarkedClocks α P N B)
    (hg : ∀ᵐ ω ∂P, good (N ω)) (hor : Time) (l : Ordered.Offers) (bp : ℝ)
    (hbp : bp ∉ tiePrices l) (m : Bool) :
    (∑' a : ℤ, rInt (N := N) (B := B) P hor (Fneg hor l bp a) a m) =
      ∫⁻ t in Ioo (0:ℝ) ((hor : ℝ)), ∫⁻ ω,
        (∑' a : ℤ, ENNReal.ofReal (-jumpAt (N ω) (B ω) t.toNNReal hor l bp m a)) ∂P := by
  rw [rTot_F_eq (N := N) (B := B) hMC hor (fun a => Fneg hor l bp a) (Fneg_meas hor l bp) m]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  apply lintegral_congr_ae
  have hq : ∀ᵐ ω ∂P, ∀ y : ℤ, ¬ ring (N ω) y t.toNNReal :=
    ae_all_iff.mpr (fun y : ℤ => Cell.quiet_at hMC.1 y t.toNNReal)
  filter_upwards [hg, hq] with ω hgn hqt
  apply tsum_congr
  intro a
  unfold Fneg
  congr 1
  exact congrArg (fun r : ℝ => -r) (Dval_insertAt_eq hgn (B ω) hor l bp a m ht.1 ht.2.le hqt hbp)

lemma rTot_pos_ne_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α : unitInterval}
    {N : Ω → Counts} {B : Ω → Bits} [IsProbabilityMeasure P]
    (hMC : MarkedClocks α P N B) (hg : ∀ᵐ ω ∂P, good (N ω)) (hor : Time) (l : Ordered.Offers)
    (bp : ℝ) (hbp : bp ∉ tiePrices l) (m : Bool) :
    (∑' a : ℤ, rInt (N := N) (B := B) P hor (Fpos hor l bp a) a m) ≠ ⊤ := by
  obtain ⟨C, hCne, hC⟩ := jump_mean hMC hor l
  rw [rTot_pos_eq_jump hMC hg hor l bp hbp m]
  have hvol : volume (Ioo (0:ℝ) ((hor : ℝ))) ≠ ⊤ := by simp
  have hle : (∫⁻ t in Ioo (0:ℝ) ((hor : ℝ)), (∫⁻ ω, (∑' a : ℤ, ENNReal.ofReal (jumpAt (N ω) (B ω) t.toNNReal hor l bp m a)) ∂P) ∂volume) ≤ ∫⁻ _t in Ioo (0:ℝ) ((hor : ℝ)), C ∂volume := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have htr : t.toNNReal ≤ hor := Real.toNNReal_le_iff_le_coe.mpr ht.2.le
    refine le_trans ?_ (hC bp m t.toNNReal htr)
    apply lintegral_mono_ae
    filter_upwards [] with ω
    exact tsum_le_tsum (fun a => ENNReal.ofReal_le_ofReal (le_abs_self _))
  rw [setLIntegral_const] at hle
  intro htop
  rw [htop] at hle
  exact ENNReal.mul_ne_top hCne hvol (top_le_iff.mp hle)

lemma rTot_neg_ne_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α : unitInterval}
    {N : Ω → Counts} {B : Ω → Bits} [IsProbabilityMeasure P]
    (hMC : MarkedClocks α P N B) (hg : ∀ᵐ ω ∂P, good (N ω)) (hor : Time) (l : Ordered.Offers)
    (bp : ℝ) (hbp : bp ∉ tiePrices l) (m : Bool) :
    (∑' a : ℤ, rInt (N := N) (B := B) P hor (Fneg hor l bp a) a m) ≠ ⊤ := by
  obtain ⟨C, hCne, hC⟩ := jump_mean hMC hor l
  rw [rTot_neg_eq_jump hMC hg hor l bp hbp m]
  have hvol : volume (Ioo (0:ℝ) ((hor : ℝ))) ≠ ⊤ := by simp
  have hle : (∫⁻ t in Ioo (0:ℝ) ((hor : ℝ)), (∫⁻ ω, (∑' a : ℤ, ENNReal.ofReal (-jumpAt (N ω) (B ω) t.toNNReal hor l bp m a)) ∂P) ∂volume) ≤ ∫⁻ _t in Ioo (0:ℝ) ((hor : ℝ)), C ∂volume := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have htr : t.toNNReal ≤ hor := Real.toNNReal_le_iff_le_coe.mpr ht.2.le
    refine le_trans ?_ (hC bp m t.toNNReal htr)
    apply lintegral_mono_ae
    filter_upwards [] with ω
    exact tsum_le_tsum (fun a => ENNReal.ofReal_le_ofReal (neg_le_abs _))
  rw [setLIntegral_const] at hle
  intro htop
  rw [htop] at hle
  exact ENNReal.mul_ne_top hCne hvol (top_le_iff.mp hle)


lemma pair_tsum_meas {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : unitInterval} {N : Ω → Counts} {B : Ω → Bits}
    (hMC : MarkedClocks α P N B) (hor : Time)
    (F : ℤ → ClockField × Time → ℝ≥0∞) (hF : ∀ a, Measurable (F a)) (m : Bool) :
    Measurable (fun p : ℝ × Ω =>
      ∑' a : ℤ, F a (insertAt (a, m) p.1.toNNReal (fieldOf (N p.2) (B p.2)), p.1.toNNReal)) := by
  apply Measurable.tsum
  intro a
  have hins_a : Measurable (fun z : Time × ClockField => insertAt (a, m) z.1 z.2) :=
    (Cell.insertion α Ω P N B hMC (a, m) hor).1
  have hXm : Measurable (fun ω : Ω => fieldOf (N ω) (B ω)) := clocks_meas hMC
  have harg : Measurable (fun p : ℝ × Ω => ((p.1.toNNReal : Time), fieldOf (N p.2) (B p.2))) :=
    (by fun_prop : Measurable (fun p : ℝ × Ω => (p.1.toNNReal : Time))).prodMk (hXm.comp measurable_snd)
  have hp1 : Measurable (fun p : ℝ × Ω =>
      insertAt (a, m) p.1.toNNReal (fieldOf (N p.2) (B p.2))) := by
    simpa only [Function.comp_def] using hins_a.comp harg
  have hpf : Measurable (fun p : ℝ × Ω =>
      F a (insertAt (a, m) p.1.toNNReal (fieldOf (N p.2) (B p.2)), p.1.toNNReal)) := by
    have hm := hF a |>.comp (hp1.prodMk (by fun_prop : Measurable (fun p : ℝ × Ω => (p.1.toNNReal : Time))))
    simpa only [Function.comp_def] using hm
  exact hpf

lemma tInt_pos_meas {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : unitInterval} {N : Ω → Counts} {B : Ω → Bits}
    (hMC : MarkedClocks α P N B) (hor : Time) (l : Ordered.Offers) (bp : ℝ) (m : Bool) :
    Measurable (fun t : ℝ => ∫⁻ ω,
      (∑' a : ℤ, Fpos hor l bp a (insertAt (a, m) t.toNNReal (fieldOf (N ω) (B ω)), t.toNNReal)) ∂P) :=
  (pair_tsum_meas hMC hor (fun a => Fpos hor l bp a) (Fpos_meas hor l bp) m).lintegral_prod_right' (ν := P)

lemma tInt_neg_meas {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : unitInterval} {N : Ω → Counts} {B : Ω → Bits}
    (hMC : MarkedClocks α P N B) (hor : Time) (l : Ordered.Offers) (bp : ℝ) (m : Bool) :
    Measurable (fun t : ℝ => ∫⁻ ω,
      (∑' a : ℤ, Fneg hor l bp a (insertAt (a, m) t.toNNReal (fieldOf (N ω) (B ω)), t.toNNReal)) ∂P) :=
  (pair_tsum_meas hMC hor (fun a => Fneg hor l bp a) (Fneg_meas hor l bp) m).lintegral_prod_right' (ν := P)

lemma inner_pos_sum_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : unitInterval} {N : Ω → Counts} {B : Ω → Bits}
    (hMC : MarkedClocks α P N B) (hg : ∀ᵐ ω ∂P, good (N ω)) (hor : Time) (l : Ordered.Offers)
    (bp : ℝ) (hbp : bp ∉ tiePrices l) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) ((hor : ℝ))) (m : Bool) :
    ∀ᵐ ω ∂P, (∑' a : ℤ, Fpos hor l bp a (insertAt (a, m) t.toNNReal (fieldOf (N ω) (B ω)), t.toNNReal)) =
      ∑' a : ℤ, ENNReal.ofReal (jumpAt (N ω) (B ω) t.toNNReal hor l bp m a) := by
  have hq : ∀ᵐ ω ∂P, ∀ y : ℤ, ¬ ring (N ω) y t.toNNReal :=
    ae_all_iff.mpr (fun y : ℤ => Cell.quiet_at hMC.1 y t.toNNReal)
  filter_upwards [hg, hq] with ω hgn hqt
  apply tsum_congr
  intro a
  unfold Fpos
  congr 1
  exact Dval_insertAt_eq hgn (B ω) hor l bp a m ht.1 ht.2.le hqt hbp

lemma inner_neg_sum_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : unitInterval} {N : Ω → Counts} {B : Ω → Bits}
    (hMC : MarkedClocks α P N B) (hg : ∀ᵐ ω ∂P, good (N ω)) (hor : Time) (l : Ordered.Offers)
    (bp : ℝ) (hbp : bp ∉ tiePrices l) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) ((hor : ℝ))) (m : Bool) :
    ∀ᵐ ω ∂P, (∑' a : ℤ, Fneg hor l bp a (insertAt (a, m) t.toNNReal (fieldOf (N ω) (B ω)), t.toNNReal)) =
      ∑' a : ℤ, ENNReal.ofReal (-jumpAt (N ω) (B ω) t.toNNReal hor l bp m a) := by
  have hq : ∀ᵐ ω ∂P, ∀ y : ℤ, ¬ ring (N ω) y t.toNNReal :=
    ae_all_iff.mpr (fun y : ℤ => Cell.quiet_at hMC.1 y t.toNNReal)
  filter_upwards [hg, hq] with ω hgn hqt
  apply tsum_congr
  intro a
  unfold Fneg
  congr 1
  exact congrArg (fun r : ℝ => -r) (Dval_insertAt_eq hgn (B ω) hor l bp a m ht.1 ht.2.le hqt hbp)

lemma tInt_jump_pos_ae_meas {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : unitInterval} {N : Ω → Counts} {B : Ω → Bits}
    (hMC : MarkedClocks α P N B) (hg : ∀ᵐ ω ∂P, good (N ω)) (hor : Time) (l : Ordered.Offers)
    (bp : ℝ) (hbp : bp ∉ tiePrices l) (m : Bool) :
    AEMeasurable (fun t => ∫⁻ ω,
      (∑' a : ℤ, ENNReal.ofReal (jumpAt (N ω) (B ω) t.toNNReal hor l bp m a)) ∂P)
      (volume.restrict (Ioo (0:ℝ) ((hor : ℝ)))) := by
  have hm := (tInt_pos_meas hMC hor l bp m).aemeasurable
    (μ := volume.restrict (Ioo (0:ℝ) ((hor : ℝ))))
  apply AEMeasurable.congr hm
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  apply lintegral_congr_ae
  filter_upwards [inner_pos_sum_ae hMC hg hor l bp hbp ht m] with ω hω
  exact hω

lemma tInt_jump_neg_ae_meas {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : unitInterval} {N : Ω → Counts} {B : Ω → Bits}
    (hMC : MarkedClocks α P N B) (hg : ∀ᵐ ω ∂P, good (N ω)) (hor : Time) (l : Ordered.Offers)
    (bp : ℝ) (hbp : bp ∉ tiePrices l) (m : Bool) :
    AEMeasurable (fun t => ∫⁻ ω,
      (∑' a : ℤ, ENNReal.ofReal (-jumpAt (N ω) (B ω) t.toNNReal hor l bp m a)) ∂P)
      (volume.restrict (Ioo (0:ℝ) ((hor : ℝ)))) := by
  have hm := (tInt_neg_meas hMC hor l bp m).aemeasurable
    (μ := volume.restrict (Ioo (0:ℝ) ((hor : ℝ))))
  apply AEMeasurable.congr hm
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  apply lintegral_congr_ae
  filter_upwards [inner_neg_sum_ae hMC hg hor l bp hbp ht m] with ω hω
  exact hω

lemma rTot_false_balance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : unitInterval} {N : Ω → Counts} {B : Ω → Bits}
    (hMC : MarkedClocks α P N B) (hg : ∀ᵐ ω ∂P, good (N ω)) (hor : Time) (l : Ordered.Offers)
    (bp : ℝ) (hbp : bp ∉ tiePrices l) (hlj : ∀ k : Fin l.size, l.site k < l.j) :
    (∑' a : ℤ, rInt (N := N) (B := B) P hor (Fpos hor l bp a) a false) =
      (∑' a : ℤ, rInt (N := N) (B := B) P hor (Fneg hor l bp a) a false) := by
  rw [rTot_pos_eq_jump hMC hg hor l bp hbp false, rTot_neg_eq_jump hMC hg hor l bp hbp false]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  apply lintegral_congr_ae
  filter_upwards [hg] with ω hgn
  have htr : t.toNNReal ≤ hor := Real.toNNReal_le_iff_le_coe.mpr ht.2.le
  exact jump_balance_S (b := B ω) (bp := bp) hgn htr hlj


def Dtot {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : Ω → Counts) (B : Ω → Bits)
    (H : ℝ) (l : Ordered.Offers) (bp : ℝ) : ℝ≥0∞ :=
  ∫⁻ r in Ioo (0:ℝ) H, ∫⁻ ω, (∑' z : ℤ, lengthDens N B H l bp r z ω) ∂P

lemma w_tsum_meas {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : unitInterval} {N : Ω → Counts} {B : Ω → Bits}
    (hMC : MarkedClocks α P N B) (hor : Time)
    (F : ℤ → ClockField × Time → ℝ≥0∞) (hF : ∀ a, Measurable (F a)) (m : Bool) (t : ℝ) :
    Measurable (fun ω : Ω =>
      ∑' a : ℤ, F a (insertAt (a, m) t.toNNReal (fieldOf (N ω) (B ω)), t.toNNReal)) := by
  apply Measurable.tsum
  intro a
  have hins_a : Measurable (fun z : Time × ClockField => insertAt (a, m) z.1 z.2) :=
    (Cell.insertion α Ω P N B hMC (a, m) hor).1
  have hXm : Measurable (fun ω : Ω => fieldOf (N ω) (B ω)) := clocks_meas hMC
  have hp1 : Measurable (fun ω : Ω =>
      insertAt (a, m) t.toNNReal (fieldOf (N ω) (B ω))) := by
    have hm := hins_a.comp ((measurable_const : Measurable (fun _ : Ω => (t.toNNReal : Time))).prodMk hXm)
    simpa only [Function.comp_def] using hm
  have hm := hF a |>.comp (hp1.prodMk (measurable_const : Measurable (fun _ : Ω => (t.toNNReal : Time))))
  simpa only [Function.comp_def] using hm

set_option maxHeartbeats 800000 in
lemma rTot_true_balance {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : unitInterval} {N : Ω → Counts} {B : Ω → Bits}
    (hMC : MarkedClocks α P N B) (hg : ∀ᵐ ω ∂P, good (N ω)) (hor : Time) (H : ℝ)
    (hhor : (hor : ℝ) = H) (l : Ordered.Offers) (bp : ℝ) (hbp : bp ∉ tiePrices l)
    (hlj : ∀ k : Fin l.size, l.site k < l.j) :
    (∑' a : ℤ, rInt (N := N) (B := B) P hor (Fpos hor l bp a) a true) =
      (∑' a : ℤ, rInt (N := N) (B := B) P hor (Fneg hor l bp a) a true) + Dtot P N B H l bp := by
  classical
  have hto : H.toNNReal = hor := by rw [← hhor, Real.toNNReal_coe]
  have hpos_eq := rTot_pos_eq_jump hMC hg hor l bp hbp true
  have hneg_eq := rTot_neg_eq_jump hMC hg hor l bp hbp true
  rw [hhor] at hpos_eq hneg_eq
  set a_pos : ℝ → ℝ≥0∞ := fun t => ∫⁻ ω,
    (∑' a : ℤ, ENNReal.ofReal (jumpAt (N ω) (B ω) t.toNNReal hor l bp true a)) ∂P with ha_pos
  set a_neg : ℝ → ℝ≥0∞ := fun t => ∫⁻ ω,
    (∑' a : ℤ, ENNReal.ofReal (-jumpAt (N ω) (B ω) t.toNNReal hor l bp true a)) ∂P with ha_neg
  set a_dens : ℝ → ℝ≥0∞ := fun t => ∫⁻ ω,
    (∑' z : ℤ, lengthDens N B H l bp t z ω) ∂P with ha_dens
  rw [hpos_eq, hneg_eq]
  have hD_eq : Dtot P N B H l bp = ∫⁻ t in Ioo (0:ℝ) H, a_dens t := by
    unfold Dtot
    rfl
  rw [hD_eq]
  have hTj_aemH : AEMeasurable a_neg (volume.restrict (Ioo (0:ℝ) H)) := by
    have h0 := tInt_jump_neg_ae_meas hMC hg hor l bp hbp true
    rw [hhor] at h0
    exact h0
  rw [← lintegral_add_left' (f := a_neg) hTj_aemH a_dens]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have htle : t ≤ (hor : ℝ) := by rw [hhor]; exact ht.2.le
  have htl : t < (hor : ℝ) := by rw [hhor]; exact ht.2
  have ht' : t ∈ Ioo (0:ℝ) ((hor : ℝ)) := ⟨ht.1, htl⟩
  have htr : t.toNNReal ≤ hor := Real.toNNReal_le_iff_le_coe.mpr htle
  have hNj_aem : AEMeasurable
      (fun ω => ∑' a : ℤ, ENNReal.ofReal (-jumpAt (N ω) (B ω) t.toNNReal hor l bp true a)) P := by
    have hw : Measurable (fun ω : Ω =>
        ∑' a : ℤ, Fneg hor l bp a (insertAt (a, true) t.toNNReal (fieldOf (N ω) (B ω)), t.toNNReal)) :=
      w_tsum_meas hMC hor (fun a => Fneg hor l bp a) (Fneg_meas hor l bp) true t
    apply hw.aemeasurable.congr
    filter_upwards [inner_neg_sum_ae hMC hg hor l bp hbp ht' true] with ω hω
    exact hω
  set n_fn : Ω → ℝ≥0∞ := fun ω =>
    ∑' a : ℤ, ENNReal.ofReal (-jumpAt (N ω) (B ω) t.toNNReal hor l bp true a) with hn_fn
  set d_fn : Ω → ℝ≥0∞ := fun ω =>
    ∑' z : ℤ, lengthDens N B H l bp t z ω with hd_fn
  have hinner := lintegral_add_left' (f := n_fn) hNj_aem d_fn
  change (∫⁻ ω, n_fn ω + d_fn ω ∂P) = _ at hinner
  rw [← hinner]
  apply lintegral_congr_ae
  filter_upwards [hg] with ω hgn
  have hb := jump_balance_E (b := B ω) (bp := bp) (r := t.toNNReal) (hor := hor) (t := H - t) hgn htr hlj hbp
  rw [hn_fn, hd_fn]
  rw [hb]
  congr 1
  apply tsum_congr
  intro z
  unfold lengthDens
  rw [hto]


lemma bool_sum_eq (g : Bool → ℝ≥0∞) : (∑ m : Bool, g m) = g false + g true := by
  rw [show (Finset.univ : Finset Bool) = {false, true} from by decide]
  simp

lemma tsum_bool_comm (f : Bool → ℤ → ℝ≥0∞) :
    (∑' a : ℤ, ∑ m : Bool, f m a) = ∑ m : Bool, ∑' a : ℤ, f m a := by
  have hb : ∀ g : Bool → ℝ≥0∞, (∑ m : Bool, g m) = g false + g true := bool_sum_eq
  simp_rw [hb]
  rw [tsum_add]

def lTot {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : Ω → Counts) (B : Ω → Bits)
    (hor : Time) (F : ℤ → ClockField × Time → ℝ≥0∞) (m : Bool) : ℝ≥0∞ :=
  ∑' a : ℤ, (∫⁻ ω, lSum N B hor (F a) a m ω ∂P)

lemma lTot_eq_integral {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : unitInterval} {N : Ω → Counts} {B : Ω → Bits}
    (hMC : MarkedClocks α P N B) (hor : Time)
    (F : ℤ → ClockField × Time → ℝ≥0∞) (hF : ∀ a, Measurable (F a)) (m : Bool) :
    lTot P N B hor F m = ∫⁻ ω, (∑' a : ℤ, lSum N B hor (F a) a m ω) ∂P := by
  unfold lTot
  exact (lintegral_tsum (fun a => lSum_aemeasurable hMC hor (hF a) a m)).symm

lemma lTot_sum_eq_integral {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : unitInterval} {N : Ω → Counts} {B : Ω → Bits}
    (hMC : MarkedClocks α P N B) (hor : Time)
    (F : ℤ → ClockField × Time → ℝ≥0∞) (hF : ∀ a, Measurable (F a)) :
    (∑ m : Bool, lTot P N B hor F m) =
      ∫⁻ ω, (∑ m : Bool, ∑' a : ℤ, lSum N B hor (F a) a m ω) ∂P := by
  have h1 : ∀ m : Bool, lTot P N B hor F m =
      ∫⁻ ω, (∑' a : ℤ, lSum N B hor (F a) a m ω) ∂P := fun m => lTot_eq_integral hMC hor F hF m
  rw [show (∑ m : Bool, lTot P N B hor F m) =
      ∑ m ∈ (Finset.univ : Finset Bool), (∫⁻ ω, (∑' a : ℤ, lSum N B hor (F a) a m ω) ∂P) from
      Finset.sum_congr rfl (fun m _ => h1 m)]
  exact (lintegral_finsetSum' _ (fun m _ => (AEMeasurable.tsum (fun a => lSum_aemeasurable hMC hor (hF a) a m)))).symm

lemma lTot_Fpos_mecke {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : unitInterval} {N : Ω → Counts} {B : Ω → Bits}
    (hMC : MarkedClocks α P N B) (hor : Time) (l : Ordered.Offers) (bp : ℝ) (m : Bool) :
    lTot P N B hor (fun a => Fpos hor l bp a) m =
      (intensity α m : ℝ≥0∞) * (∑' a : ℤ, rInt (N := N) (B := B) P hor (Fpos hor l bp a) a m) := by
  unfold lTot
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro a
  exact mecke_F_per hMC hor (Fpos_meas hor l bp a) a m

lemma lTot_Fneg_mecke {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : unitInterval} {N : Ω → Counts} {B : Ω → Bits}
    (hMC : MarkedClocks α P N B) (hor : Time) (l : Ordered.Offers) (bp : ℝ) (m : Bool) :
    lTot P N B hor (fun a => Fneg hor l bp a) m =
      (intensity α m : ℝ≥0∞) * (∑' a : ℤ, rInt (N := N) (B := B) P hor (Fneg hor l bp a) a m) := by
  unfold lTot
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro a
  exact mecke_F_per hMC hor (Fneg_meas hor l bp a) a m

lemma lTot_Fpos_ne_top {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : unitInterval} {N : Ω → Counts} {B : Ω → Bits}
    (hMC : MarkedClocks α P N B) (hg : ∀ᵐ ω ∂P, good (N ω)) (hor : Time) (l : Ordered.Offers)
    (bp : ℝ) (hbp : bp ∉ tiePrices l) (m : Bool) :
    lTot P N B hor (fun a => Fpos hor l bp a) m ≠ ⊤ := by
  rw [lTot_Fpos_mecke hMC hor l bp m]
  exact ENNReal.mul_ne_top (by simp) (rTot_pos_ne_top hMC hg hor l bp hbp m)

lemma lTot_Fneg_ne_top {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : unitInterval} {N : Ω → Counts} {B : Ω → Bits}
    (hMC : MarkedClocks α P N B) (hg : ∀ᵐ ω ∂P, good (N ω)) (hor : Time) (l : Ordered.Offers)
    (bp : ℝ) (hbp : bp ∉ tiePrices l) (m : Bool) :
    lTot P N B hor (fun a => Fneg hor l bp a) m ≠ ⊤ := by
  rw [lTot_Fneg_mecke hMC hor l bp m]
  exact ENNReal.mul_ne_top (by simp) (rTot_neg_ne_top hMC hg hor l bp hbp m)

lemma lTot_sum_eq_jumpTotal_pos {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : unitInterval} {N : Ω → Counts} {B : Ω → Bits}
    (hMC : MarkedClocks α P N B) (hg : ∀ᵐ ω ∂P, good (N ω)) (hor : Time) (l : Ordered.Offers) (bp : ℝ) :
    (∑ m : Bool, lTot P N B hor (fun a => Fpos hor l bp a) m) =
      ∫⁻ ω, jumpTotal 1 (N ω) (B ω) hor l bp ∂P := by
  rw [lTot_sum_eq_integral hMC hor (fun a => Fpos hor l bp a) (Fpos_meas hor l bp)]
  apply lintegral_congr_ae
  have hall : ∀ᵐ ω ∂P, ∀ a : ℤ, ∀ m : Bool,
      lSum N B hor (Fpos hor l bp a) a m ω =
        ∑ k ∈ Finset.range (fieldOf (N ω) (B ω) (a, m) hor),
          ENNReal.ofReal (ringJump (N ω) (B ω) (point (fieldOf (N ω) (B ω)) (a, m) hor k) hor l bp a) :=
    ae_all_iff.mpr (fun a : ℤ => ae_all_iff.mpr (fun m : Bool => lSum_fpos_ae hg hor l bp a m))
  filter_upwards [hall] with ω hK
  simp_rw [hK]
  simp only [jumpTotal, one_mul]
  exact (tsum_bool_comm (fun m a =>
    ∑ k ∈ Finset.range (fieldOf (N ω) (B ω) (a, m) hor),
      ENNReal.ofReal (ringJump (N ω) (B ω) (point (fieldOf (N ω) (B ω)) (a, m) hor k) hor l bp a))).symm

lemma lTot_sum_eq_jumpTotal_neg {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : unitInterval} {N : Ω → Counts} {B : Ω → Bits}
    (hMC : MarkedClocks α P N B) (hg : ∀ᵐ ω ∂P, good (N ω)) (hor : Time) (l : Ordered.Offers) (bp : ℝ) :
    (∑ m : Bool, lTot P N B hor (fun a => Fneg hor l bp a) m) =
      ∫⁻ ω, jumpTotal (-1) (N ω) (B ω) hor l bp ∂P := by
  rw [lTot_sum_eq_integral hMC hor (fun a => Fneg hor l bp a) (Fneg_meas hor l bp)]
  apply lintegral_congr_ae
  have hall : ∀ᵐ ω ∂P, ∀ a : ℤ, ∀ m : Bool,
      lSum N B hor (Fneg hor l bp a) a m ω =
        ∑ k ∈ Finset.range (fieldOf (N ω) (B ω) (a, m) hor),
          ENNReal.ofReal (-ringJump (N ω) (B ω) (point (fieldOf (N ω) (B ω)) (a, m) hor k) hor l bp a) :=
    ae_all_iff.mpr (fun a : ℤ => ae_all_iff.mpr (fun m : Bool => lSum_fneg_ae hg hor l bp a m))
  filter_upwards [hall] with ω hK
  simp_rw [hK]
  simp only [jumpTotal, neg_one_mul]
  exact (tsum_bool_comm (fun m a =>
    ∑ k ∈ Finset.range (fieldOf (N ω) (B ω) (a, m) hor),
      ENNReal.ofReal (-ringJump (N ω) (B ω) (point (fieldOf (N ω) (B ω)) (a, m) hor k) hor l bp a))).symm

lemma aemeasurable_finsetSum_gen {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ι : Type*} (T : Finset ι) {f : ι → Ω → ℝ≥0∞} (hf : ∀ s ∈ T, AEMeasurable (f s) μ) :
    AEMeasurable (fun ω => ∑ s ∈ T, f s ω) μ := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    have h0 : AEMeasurable (fun _ : Ω => (0 : ℝ≥0∞)) μ := aemeasurable_const
    exact h0.congr (Filter.Eventually.of_forall (fun ω => by simp))
  | insert a t ha ih =>
    have hadd := (hf a (Finset.mem_insert_self a t)).add (ih (fun s hs => hf s (Finset.mem_insert_of_mem hs)))
    apply AEMeasurable.congr hadd
    filter_upwards [] with ω
    simp [Finset.sum_insert ha]

end TetrominoDeposition.Exchange.PriceIdentity
