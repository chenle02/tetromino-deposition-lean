/-
Le Chen. The pairs of a cut and clocks where a cut with weight has no witnesses lie in
one measurable set, null at almost every cut off a clock event. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.OptionsPaths
public import TetrominoDeposition.Exchange.PriceTableClosure
public import TetrominoDeposition.Exchange.TimesCrude

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Exchange

open Shells PriceSample PriceTable
open Graphical (Counts Time)

section Price

variable {n : Counts} {b : Cell.Bits} {hor r : Time} {l : Ordered.Offers} {o : Cut}

/-- The prices with strict labels are open, so one of them is rational. -/
lemma rational_price (h : (priceSet n b r hor l o).Nonempty) :
    ∃ q : ℚ, (q:ℝ) ∈ priceSet n b r hor l o := by
  obtain ⟨t,h1,h2,h3⟩ := h
  obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt h1)
  obtain ⟨j,hj⟩ := WithBot.ne_bot_iff_exists.mp
    (show dJ n b r hor l (o.2+1) ≠ ⊥ from fun e => by
      rw [e,WithBot.bot_add] at h2
      exact absurd h2 not_lt_bot)
  have key : ∀ u : ℝ, dJ n b r hor l o.2 + (u:WithBot ℝ) < dA n b r hor l o.2 →
      dA n b r hor l (o.2+1) < dJ n b r hor l (o.2+1) + (u:WithBot ℝ) →
      (uVal n b r hor l o u ≠ wVal n b r hor l o u ↔ a ≠ j+u) := by
    intro u k1 k2
    have e1 : uVal n b r hor l o u = a := by
      rw [uVal,fArr,max_eq_left k1.le,← ha]; rfl
    have e2 : wVal n b r hor l o u = j+u := by
      rw [wVal,fArr,max_eq_right k2.le,← hj]; rfl
    rw [e1,e2]
  have o1 : IsOpen {u : ℝ | dJ n b r hor l o.2 + (u:WithBot ℝ) < dA n b r hor l o.2} := by
    rw [← ha]
    cases dJ n b r hor l o.2 with
    | bot => simp
    | coe x =>
      have : {u : ℝ | (x:WithBot ℝ) + (u:WithBot ℝ) < (a:WithBot ℝ)} = {u | x+u < a} := by
        ext u
        exact WithBot.coe_lt_coe
      rw [this]
      exact isOpen_lt (by fun_prop) continuous_const
  have o2 : IsOpen {u : ℝ | dA n b r hor l (o.2+1) <
      dJ n b r hor l (o.2+1) + (u:WithBot ℝ)} := by
    rw [← hj]
    cases dA n b r hor l (o.2+1) with
    | bot =>
      have : {u : ℝ | (⊥:WithBot ℝ) < (j:WithBot ℝ) + (u:WithBot ℝ)} = univ :=
        eq_univ_of_forall fun u => WithBot.bot_lt_coe (j+u)
      rw [this]; exact isOpen_univ
    | coe x =>
      have : {u : ℝ | (x:WithBot ℝ) < (j:WithBot ℝ) + (u:WithBot ℝ)} = {u | x < j+u} := by
        ext u
        exact WithBot.coe_lt_coe
      rw [this]
      exact isOpen_lt continuous_const (by fun_prop)
  have o3 : IsOpen {u : ℝ | a ≠ j+u} := isOpen_ne_fun continuous_const (by fun_prop)
  obtain ⟨q,⟨q1,q2⟩,q3⟩ := Rat.denseRange_cast.exists_mem_open ((o1.inter o2).inter o3)
    ⟨t,⟨h1,h2⟩,(key t h1 h2).mp h3⟩
  exact ⟨q,q1,q2,(key q q1 q2).mpr q3⟩

end Price

lemma PathsAt.mono {n : Counts} {b : Cell.Bits} {N s t : ℝ} {l : Ordered.Offers} {o : Cut}
    (h : PathsAt n b N l o s) (hst : s ≤ t) : PathsAt n b N l o t := by
  have hc : ∀ u : WithBot ℝ, u + (s:WithBot ℝ) ≤ u + (t:WithBot ℝ) := fun u => by
    gcongr
  obtain ⟨h1,h2,h3,k,p,q,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13⟩ := h
  exact ⟨h1,h2.trans (hc _),h3.trans (hc _),k,p,q,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,
    a12.trans hst,a13.trans hst⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {α : unitInterval} {N : Ω → Counts} {B : Ω → Cell.Bits} {W : ℕ → ℝ} {ζ g : ℝ} {good : Set Ω}

/-- The value conditions of `paths_of_values`. -/
def Valued (n : Counts) (b : Cell.Bits) (M : ℝ) (l : Ordered.Offers) (s : ℝ) (o : Cut) : Prop :=
  (∃ q : ℚ, (q:ℝ) ∈ priceSet n b (M-o.1).toNNReal M.toNNReal l o) ∧
  mABot n b M.toNNReal l ≤ dA n b (M-o.1).toNNReal M.toNNReal l o.2 +
    hMax n b (M-o.1).toNNReal o.2 + (s:WithBot ℝ) ∧
  mJBot n b M.toNNReal l ≤ dJ n b (M-o.1).toNNReal M.toNNReal l (o.2+1) +
    hMax n b (M-o.1).toNNReal (o.2+1) + (s:WithBot ℝ)

lemma valued_meas (hN : Measurable N) (hB : Measurable B) (hS : MeasurableSet good)
    (hg : ∀ ω ∈ good, Graphical.good (N ω)) {M : ℝ} (hM : 0 ≤ M) (l : Ordered.Offers) (s : ℝ) :
    MeasurableSet {z : Cut × Ω | z.2 ∈ good ∧ Valued (N z.2) (B z.2) M l s z.1} := by
  have h1 : Measurable fun z : Cut × Ω => N z.2 := hN.comp measurable_snd
  have h2 : Measurable fun z : Cut × Ω => B z.2 := hB.comp measurable_snd
  have h3 : Measurable fun z : Cut × Ω => M - z.1.1 := by fun_prop
  have h4 : MeasurableSet {z : Cut × Ω | z.2 ∈ good} := hS.preimage measurable_snd
  have h5 : ∀ z ∈ {z : Cut × Ω | z.2 ∈ good}, Graphical.good (N z.2) := fun z hz => hg _ hz
  have h6 : Measurable fun z : Cut × Ω => z.1.2 := by fun_prop
  have h7 : Measurable fun z : Cut × Ω => z.1.2+1 := h6.add_const 1
  have hh : (M.toNNReal:ℝ) = M := Real.coe_toNNReal _ hM
  have m1 : MeasurableSet {z : Cut × Ω | z.2 ∈ good ∧ ∃ q : ℚ,
      (q:ℝ) ∈ priceSet (N z.2) (B z.2) (M-z.1.1).toNNReal M.toNNReal l z.1} := by
    have : {z : Cut × Ω | z.2 ∈ good ∧ ∃ q : ℚ,
        (q:ℝ) ∈ priceSet (N z.2) (B z.2) (M-z.1.1).toNNReal M.toNNReal l z.1} =
        ⋃ q : ℚ, {z | z ∈ {z : Cut × Ω | z.2 ∈ good} ∧
          (q:ℝ) ∈ priceSet (N z.2) (B z.2) (M-z.1.1).toNNReal M.toNNReal l z.1} := by
      ext z; simp
    rw [this]
    exact MeasurableSet.iUnion fun q => priceSet_measJ (bpf := fun _ => (q:ℝ))
      (ofn := fun z : Cut × Ω => z.1) h1 h2 h3 measurable_const measurable_fst M hh hM l h4 h5
  have wA := WbMeas.addW (WbMeas.addW
    (WbMeas.compInt _ h6 fun k => dAJ h1 h2 h3 M.toNNReal M hh hM l k h4 h5)
    (WbMeas.compInt _ h6 fun k => hMaxJ h1 h2 h3 k h4 h5)) (WbMeas.constW s)
  have wJ := WbMeas.addW (WbMeas.addW
    (WbMeas.compInt _ h7 fun k => dJJ h1 h2 h3 M.toNNReal M hh hM l k h4 h5)
    (WbMeas.compInt _ h7 fun k => hMaxJ h1 h2 h3 k h4 h5)) (WbMeas.constW s)
  have m2 := WbMeas.leMeas h4 (WbMeas.mABotW h1 h2 M.toNNReal l h4 h5) wA
  have m3 := WbMeas.leMeas h4 (WbMeas.mJBotW h1 h2 M.toNNReal l h4 h5) wJ
  convert m1.inter (m2.inter m3) using 1
  ext z
  simp only [Valued,mem_ofPred_eq,mem_inter_iff]
  tauto

/-- The pairs where a cut with weight has no witnesses at slack s. -/
def lost (F : Family Ω) (N : Ω → Counts) (B : Ω → Cell.Bits) (n : ℕ) (l : Ordered.Offers)
    (s : ℝ) : Set (Cut × Ω) :=
  {z | 0 < (F.sample n l).weight z.1 z.2 ∧ ¬ Valued (N z.2) (B z.2) (F.N n) l s z.1}

lemma weight_good {n : ℕ} {l : Ordered.Offers} {o : Cut} {ω : Ω}
    (h : 0 < ((priceFamily N B (α:ℝ) W ζ g good).sample n l).weight o ω) : ω ∈ good := by
  classical
  by_contra hg
  refine absurd h (not_lt.mpr (le_of_eq ?_))
  change (ite _ _ _ : ℝ) + ite _ _ _ = 0
  rw [ite_eq_right hg,ite_eq_right hg,add_zero]

lemma lost_meas [IsProbabilityMeasure P] (hN : MarkedClocks α P N B) (hG : GoodSet P N B ζ good)
    (n : ℕ) (l : Ordered.Offers) (s : ℝ) :
    MeasurableSet (lost (priceFamily N B (α:ℝ) W ζ g good) N B n l s) := by
  have h1 := ((priceSampleSupply α W ζ g Ω P N B good hN hG).1 n l).weight_meas
  have h2 := valued_meas hN.1.1 hN.2.1 hG.1 hG.2.2.1
    (show 0 ≤ (priceFamily N B (α:ℝ) W ζ g good).N n from Real.rpow_nonneg n.cast_nonneg _) l s
  have h3 : MeasurableSet {z : Cut × Ω |
      0 < ((priceFamily N B (α:ℝ) W ζ g good).sample n l).weight z.1 z.2} :=
    measurableSet_lt measurable_const h1
  convert h3.diff h2 using 1
  ext z
  simp only [lost,mem_ofPred_eq,Set.mem_sdiff]
  constructor
  · exact fun h => ⟨h.1,fun k => h.2 k.2⟩
  · exact fun h => ⟨h.1,fun k => h.2 ⟨weight_good h.1,k⟩⟩

/-- Off the set every cut with weight inside the horizon has its witnesses. -/
lemma paths_off (hG : GoodSet P N B ζ good) {n : ℕ} {l : Ordered.Offers} {s : ℝ} {o : Cut} {ω : Ω}
    (h : (o,ω) ∉ lost (priceFamily N B (α:ℝ) W ζ g good) N B n l s)
    (h0 : 0 ≤ o.1) (h1 : o.1 ≤ (priceFamily N B (α:ℝ) W ζ g good).N n)
    (hw : 0 < ((priceFamily N B (α:ℝ) W ζ g good).sample n l).weight o ω) :
    PathsAt (N ω) (B ω) ((priceFamily N B (α:ℝ) W ζ g good).N n) l o s := by
  have h2 : Valued (N ω) (B ω) ((priceFamily N B (α:ℝ) W ζ g good).N n) l s o :=
    not_not.mp fun k => h ⟨hw,k⟩
  obtain ⟨⟨q,hq⟩,h3,h4⟩ := h2
  exact paths_of_values (hG.2.2.1 ω (weight_good hw)) (by linarith) h0 ⟨q,hq⟩ h3 h4

/-- The set is null at almost every cut, off an event with the witnesses at
almost every cut. -/
lemma lost_null [IsProbabilityMeasure P] (hN : MarkedClocks α P N B) (hG : GoodSet P N B ζ good)
    {n : ℕ} {l : Ordered.Offers} {s : ℝ} {E : Set Ω} (hE : MeasurableSet E)
    (h : ∀ ω ∉ E, ∀ᵐ o ∂(priceFamily N B (α:ℝ) W ζ g good).ν n,
      0 < ((priceFamily N B (α:ℝ) W ζ g good).sample n l).weight o ω →
        PathsAt (N ω) (B ω) ((priceFamily N B (α:ℝ) W ζ g good).N n) l o s) (A : Set Cut) :
    ∀ᵐ o ∂((priceFamily N B (α:ℝ) W ζ g good).ν n).restrict A,
      P {ω | (o,ω) ∈ lost (priceFamily N B (α:ℝ) W ζ g good) N B n l s ∧ ω ∉ E} = 0 := by
  set F := priceFamily N B (α:ℝ) W ζ g good with hF
  have hm : MeasurableSet (lost F N B n l s ∩ {z | z.2 ∉ E}) :=
    (lost_meas hN hG n l s).inter (hE.compl.preimage measurable_snd)
  have hs : SFinite (F.ν n) := by
    change SFinite (cuts _ _)
    unfold cuts
    infer_instance
  have hz : ((F.ν n).prod P) (lost F N B n l s ∩ {z | z.2 ∉ E}) = 0 := by
    rw [Measure.prod_apply_symm hm]
    refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun ω => ?_)
    by_cases hω : ω ∈ E
    · have : (fun o => (o,ω)) ⁻¹' (lost F N B n l s ∩ {z | z.2 ∉ E}) = ∅ := by
        ext o; simp [hω]
      simp only [this,measure_empty]; rfl
    · refine measure_mono_null (fun o ho => ?_) (ae_iff.mp (h ω hω))
      intro k
      obtain ⟨k1,k2,k3,-⟩ := k ho.1.1
      exact ho.1.2 ⟨rational_price k1,k2,k3⟩
  exact ae_restrict_of_ae ((Measure.measure_prod_null hm).mp hz)

end TetrominoDeposition.Exchange
