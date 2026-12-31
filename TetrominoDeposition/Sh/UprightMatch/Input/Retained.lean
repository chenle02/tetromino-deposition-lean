/-
Le Chen. T:sh-order, I14c, the input of J2. The weights with a cap
are at most the full weight, so the exceptional mass of R4 bounds that of the
two experiments.
-/
module

public import TetrominoDeposition.Sh.UprightMatch.Input.AtCuts
public import TetrominoDeposition.Sh.UprightPositiveCutsProofMoments
public import TetrominoDeposition.Sh.SquareMatch.Assembly.Lift
public import TetrominoDeposition.Sh.SquareMatch.Assembly.Product

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Function Set
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.Upright.Matching.Build

open Shells Exchange Graphical
open Shells.Variables (Scales Readers radius side assign)
open Cell (AxisZ Copies Tag fillAt)
open Upright.Cuts (Data eta)

universe u

open SquareMatch.Build (Higher high countHigh liftCut up high_prob clocks keep groupCuts
  two_errors)

variable {t : Swap.Trial} {B : Swap.Setting} {F : Design} {M : Swap.Space} {g : ℝ → ℝ}
  {S : Scales}

/-- On the good samples the capped price is at most the full one. -/
lemma capped_weight {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {d : Data} {L : ℝ} (U : PriceUnits) (hN : Clocks P N)
    (hd : d.Allowed S 4 (1/4)) (hL : 0 < L) :
    ∀ᵐ x ∂(cuts 1 d.H).prod P, let s := Refill.system d (N x.2) x.1
      0 ≤ Windows.capped s L + Windows.meeting s ∧
        Windows.capped s L + Windows.meeting s ≤ d.weight (N x.2) x.1 := by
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
  have := Refill.First.sigma d.H
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Refill.First.ages d.H),
    Measure.quasiMeasurePreserving_snd.ae hG.2.1] with x ho hw
  have hle : (d.atCut (N x.2) x.1).r ≤ d.H := Real.toNNReal_le_iff_le_coe.mpr
    (sub_le_self _ ho.1.le)
  have hh := (U _ (hG.2.2.1 _ hw) _ d.H hle d.list x.1).2.2.1
  have h1 := hr.capped_nonneg (4*L) x.1 x.2 (by positivity)
  have h2 := hr.capped_le (4*L) x.1 x.2 (by positivity)
  have h3 := hr.meeting_nonneg x.1 x.2
  simp only [s,Bar.barFamily,he,Real.toNNReal_coe,ite_eq_left hw] at h1 h2 h3
  dsimp only [Windows.capped,Windows.meeting,Refill.system,System.rest]
  rw [Real.toNNReal_coe]
  exact ⟨add_nonneg (div_nonneg h1 (by norm_num)) h3,
    add_le_add ((div_le_div_of_nonneg_right h2 (by norm_num)).trans_eq hh) le_rfl⟩

/-- The weight of the copy k with its cap. -/
def amount (t : Swap.Trial) (k : Bool) (x : Cut × Clock) : ℝ :=
  let s := Refill.system (data t k) (Swap.counts x.2) x.1
  Windows.capped s t.L + Windows.meeting s

/-- The same weight without the cap. -/
def whole (t : Swap.Trial) (k : Bool) (x : Cut × Clock) : ℝ :=
  (data t k).weight (Swap.counts x.2) x.1

def heavy (t : Swap.Trial) (k : Bool) : Measure (Cut × Clock) :=
  (t.volume.prod t.M.μ).withDensity fun x => ENNReal.ofReal (whole t k x)

lemma volume_le (ht : 0 < t.T) (k : Bool) : t.volume ≤ cuts 1 (data t k).H := by
  have he : ((data t k).H : ℝ) = t.T := Real.coe_toNNReal _ ht.le
  rw [he]
  exact Measure.restrict_le_self

lemma lift_cut (hm : t.M.Law) (k : Bool) : MeasurePreserving liftCut
    ((cuts 1 (data t k).H).prod t.M.μ) ((cuts 1 (data t k).H).prod (high.{u} t.M)) := by
  have := hm.1
  have : IsProbabilityMeasure (high.{u} t.M) := high_prob hm
  have := Refill.First.sigma (data t k).H
  exact (MeasurePreserving.id _).prod (up t.M)

lemma compare (hm : t.M.Law) (ht : 0 < t.T) (k : Bool) {U : Set (Cut × Higher.{u})}
    (hu : MeasurableSet U) :
    heavy t k (liftCut ⁻¹' U) ≤ Refill.mass (high t.M) countHigh (data t k) U := by
  have := hm.1
  have : IsProbabilityMeasure (high.{u} t.M) := high_prob hm
  have := Refill.First.sigma (data t k).H
  unfold heavy Refill.mass
  rw [withDensity_apply _ (liftCut.measurable hu),withDensity_apply _ hu,
    ← (lift_cut hm k).setLIntegral_comp_preimage_emb liftCut.measurableEmbedding]
  exact lintegral_mono' (Measure.restrict_mono le_rfl
    (Measure.prod_mono (volume_le ht k) le_rfl)) (le_refl _)

lemma whole_meas (U : PriceUnits) (hm : t.M.Law) (ht : 0 < t.T) (k : Bool)
    (hd : (data t k).Allowed S 4 (1/4)) :
    AEMeasurable (fun x => ENNReal.ofReal (whole t k x)) (t.volume.prod t.M.μ) := by
  have := hm.1
  have : IsProbabilityMeasure (high.{0} t.M) := high_prob hm
  have := Refill.First.sigma (data t k).H
  have h := (Refill.First.joint U (clocks.{0} hm) hd).comp_quasiMeasurePreserving
    (lift_cut hm k).quasiMeasurePreserving
  exact (h.mono_measure (Measure.prod_mono (volume_le ht k) le_rfl)).aemeasurable.ennreal_ofReal

lemma amount_le (U : PriceUnits) (hm : t.M.Law) (ht : 0 < t.T) (k : Bool)
    (hd : (data t k).Allowed S 4 (1/4)) :
    ∀ᵐ x ∂t.volume.prod t.M.μ, 0 ≤ amount t k x ∧ amount t k x ≤ whole t k x := by
  have := hm.1
  have : IsProbabilityMeasure (high.{0} t.M) := high_prob hm
  have := Refill.First.sigma (data t k).H
  have hl : 0 < t.L := Swap.Restore.cap_pos _ _
  exact ae_mono (Measure.prod_mono (volume_le ht k) le_rfl)
    ((lift_cut hm k).quasiMeasurePreserving.ae (capped_weight U (clocks.{0} hm) hd hl))

lemma mass_product (U : PriceUnits) (hm : t.M.Law) (ht : 0 < t.T)
    (hd : ∀ k, (data t k).Allowed S 4 (1/4)) {V : Set ((Cut × Clock) × (Cut × Clock))}
    (hu : MeasurableSet V) :
    mass t (groupCuts ⁻¹' V) ≤ (heavy t true).prod (heavy t false) V := by
  have := hm.1
  have := Swap.Restore.finite t
  have hp : MeasurePreserving groupCuts t.law
      ((t.volume.prod t.M.μ).prod (t.volume.prod t.M.μ)) := Swap.Restore.pair t.volume t.M.μ
  unfold heavy mass
  rw [prod_withDensity₀ (whole_meas U hm ht true (hd true)) (whole_meas U hm ht false (hd false)),
    withDensity_apply _ hu,
    ← hp.setLIntegral_comp_preimage_emb groupCuts.measurableEmbedding]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae (hp.quasiMeasurePreserving.fst.ae
      (amount_le U hm ht true (hd true))),
    ae_restrict_of_ae (hp.quasiMeasurePreserving.snd.ae
      (amount_le U hm ht false (hd false)))] with x h1 h2
  change ENNReal.ofReal (amount t false (groupCuts x).2 * amount t true (groupCuts x).1) ≤
    ENNReal.ofReal (whole t true (groupCuts x).1) * ENNReal.ofReal (whole t false (groupCuts x).2)
  rw [← ENNReal.ofReal_mul (h1.1.trans h1.2),mul_comm (whole t true _)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul h2.2 h1.2 h1.1 (h2.1.trans h2.2))

def Meets (B : Swap.Setting) (F : Design) (d : Data) (m : Counts) (o : Cut) (j : ℕ) : Prop :=
  Refill.Tests B.S d m o (radius j) F.D₀ F.ξ F.ξ' B.w

def Accepted (B : Swap.Setting) (F : Design) (d : Data) (m : Counts) (o : Cut) : Prop :=
  Usable B.S B.ρ F.τ (Refill.cap B.b₀ d.n) d m o ∧
  Refill.Most B.ρ d.n (1/50) (Meets B F d m o)

def Retained (t : Swap.Trial) (F : Design) (k : Bool) (tot err : ℝ) : Prop :=
  heavy t k univ ≤ ENNReal.ofReal tot ∧
  ∃ U : Set (Cut × Clock), MeasurableSet U ∧ heavy t k Uᶜ ≤ ENNReal.ofReal err ∧
    ∀ x ∈ U, Accepted t.B F (data t k) (Swap.counts x.2) x.1

/-- The second moment of the mass can use any positive power. Take half the
saving from the exceptional set of R4. -/
theorem retained (paths : UprightPaths.{u}) (U : PriceUnits) {P₅ v : ℝ}
    (hmass : Cuts.MassBound.{u} B.S 4 (1/4) P₅) (hs : B.S.Physical g) (hr : InRange B)
    (hm : M.Law) (hc : Chosen.{u} B F M v) :
    ∃ C K c : ℝ, 0 < C ∧ 0 < K ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ l : Bool → Ordered.Offers, let t : Swap.Trial := ⟨B,M,n,l⟩
        t.Allowed → ∀ k, Retained t F k (K*(n : ℝ)^(c/2)) (C*(n : ℝ)^(-c)) := by
  obtain ⟨C,c,n₀,hC,hc',hn₀,H⟩ := hc.meets
  obtain ⟨K,n₁,hK,_,hK'⟩ := hmass.total 2 (c/2) (by norm_num) (by positivity)
  have hρ := hr.1
  have hζ : B.ζ < 1/2 := hr.2.1.2.trans_lt hρ.2
  have hτ := hc.tau
  have hsmall : ∀ᶠ n : ℝ in atTop, C*n^(-c) ≤ F.τ/5 := by
    filter_upwards [Ordered.absorb_power (C/(F.τ/5)) (show -c < (0:ℝ) by linarith)]
      with x hx
    rwa [div_mul_eq_mul_div,Real.rpow_zero,div_le_iff₀ (by positivity),one_mul] at hx
  have huse := usable paths hs hρ (by linarith : B.ζ ≤ 1) hτ
  have tend : Tendsto Nat.cast atTop (atTop : Filter ℝ) := tendsto_natCast_atTop_atTop
  have : IsProbabilityMeasure (high.{u} M) := high_prob hm
  have hN := clocks.{u} hm
  refine ⟨C,K,c,hC,hK,hc',?_⟩
  filter_upwards [tend.eventually_ge_atTop n₀,tend.eventually_ge_atTop n₁,
    tend.eventually hsmall,tend.eventually huse] with n hn hn' hsmall' hu
  intro l t ha k
  let d := data t k
  have hn1 := hn₀.trans hn
  have ht : 0 < t.T := zero_lt_one.trans_le (hn1.trans (Swap.Restore.hor_one hn1 hr.2.1.1))
  have hd := regime (t := t) hs hr hn1 ha k
  obtain ⟨hi,hb⟩ := hK' d hn' hd.1 _ _ _ hN
  have hl := Refill.First.law U hN hd.1 hi (hb.1.integrable (by norm_num))
  obtain ⟨E,⟨_,_,herr,hgood⟩,hmost⟩ := H _ _ _ hN d hn hd
  have hu' : ∀ᵐ x ∂Refill.mass (high.{u} M) countHigh d,
      x ∉ Refill.Discard B.ρ countHigh d E → Accepted B F d (countHigh x.2) x.1 := by
    filter_upwards [hl.contributes hN hd.1] with x hx
    intro h
    have ho : x.1 ∈ bulk d.n d.H B.ρ := by
      by_contra hnot
      exact h (Or.inl hnot)
    have he : x.2 ∈ E := by
      by_contra hnot
      exact h (Or.inr (Or.inl hnot))
    exact ⟨hu d rfl hd _ x.1 ho _ _ (Swap.Restore.cap_pos _ _) hsmall'
      ((hgood x.2 he).2 _ ho hx.1 hx.2),hmost _ he _ ho hx.1 hx.2⟩
  obtain ⟨V,hV,hb',hacc⟩ := keep herr hu'
  refine ⟨?_,liftCut ⁻¹' V,liftCut.measurable hV,
    (compare (t := t) hm ht k hV.compl).trans hb',fun x hx => hacc (liftCut x) hx⟩
  exact (compare (t := t) hm ht k (MeasurableSet.univ (α := Cut × Higher.{u}))).trans (hl.total hb)

def Both (t : Swap.Trial) (F : Design) (x : Pairs) : Prop :=
  ∀ k, Accepted t.B F (data t k) (Swap.counts (side k x.2)) (side k x.1)

theorem both {C K c : ℝ} (U : PriceUnits) (hm : t.M.Law) (ht : 0 < t.T)
    (hd : ∀ k, (data t k).Allowed S 4 (1/4)) (hn : 0 < (t.n : ℝ)) (hC : 0 < C) (hK : 0 < K)
    (ret : ∀ k, Retained t F k (K*(t.n : ℝ)^(c/2)) (C*(t.n : ℝ)^(-c))) :
    ∃ V : Set Pairs, MeasurableSet V ∧
      mass t Vᶜ ≤ ENNReal.ofReal (2*K*C*(t.n : ℝ)^(-(c/2))) ∧ ∀ x ∈ V, Both t F x := by
  obtain ⟨hu,V,hV,hV',h₁⟩ := ret true
  obtain ⟨hv',W,hW,hW',h₂⟩ := ret false
  refine ⟨groupCuts ⁻¹' (V ×ˢ W),groupCuts.measurable (hV.prod hW),?_,?_⟩
  · rw [← preimage_compl]
    refine (mass_product U hm ht hd (hV.prod hW).compl).trans ?_
    refine (two_errors ENNReal.ofReal_ne_top hu hv' hV' hW').trans ?_
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [show -(c/2) = c/2 + -c by ring,Real.rpow_add hn]
    exact le_of_eq (by ring)
  · intro x hx k
    cases k
    · exact h₂ (groupCuts x).2 hx.2
    · exact h₁ (groupCuts x).1 hx.1

end TetrominoDeposition.Sh.Upright.Matching.Build
