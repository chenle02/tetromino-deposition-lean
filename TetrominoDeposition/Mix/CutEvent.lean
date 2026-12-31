/-
Le Chen. Proof of D9 of plan (c), for L:mix-options: the discarded event E and the set Z of
pairs (cut, ω) where a cut with weight has no witnesses. Z is measurable, and null at almost
every cut off E. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.CutOptionsTarget
public import TetrominoDeposition.Mix.CutNear
public import TetrominoDeposition.Mix.CutSites
public import TetrominoDeposition.Exchange.OptionsPairs
import TetrominoDeposition.Mix.CutWitness.Threshold
import TetrominoDeposition.Exchange.PriceIdentitiesParam.SampleFacts
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

universe v

namespace TetrominoDeposition.Mix

open Ages (Diagram)
open Exchange

section Pairs

variable {S : Type*} [MeasurableSpace S] (X : Diagram S) {hor : ℕ → ℝ} {good : Set S} {n : ℕ}
  {l : Ordered.Offers} {t : ℝ}

/-- The pairs (cut, ω) where a cut with weight has no witnesses at the slack t. -/
def cutLost (hor : ℕ → ℝ) (good : Set S) (n : ℕ) (l : Ordered.Offers) (t : ℝ) : Set (Cut × S) :=
  {z | 0 < ((stickyFamily X hor good).sample n l).weight z.1 z.2 ∧
    ¬ Valued (X.N z.2) (X.B z.2) (hor n) l t z.1}

lemma weight_sample {o : Cut} {ω : S} (h : 0 < ((stickyFamily X hor good).sample n l).weight o ω) :
    ω ∈ good := by
  classical
  by_contra hg
  refine absurd h (not_lt.mpr (le_of_eq ?_))
  change (ite _ _ _ : ℝ) + ite _ _ _ = 0
  rw [ite_eq_right hg,ite_eq_right hg,add_zero]

lemma cutLost_meas (hG : GoodSetP X.law X.N X.B hor good) (h0 : 0 ≤ hor n) :
    MeasurableSet (cutLost X hor good n l t) := by
  have h1 : Measurable (Function.uncurry ((stickyFamily X hor good).sample n l).weight) :=
    (D1.price_measP X.clocks hG n l h0).add (D1.meeting_measP X.clocks hG n l h0)
  have h2 := valued_meas X.clocks.1.1 X.clocks.2.1 hG.1 hG.2.2.1 h0 l t
  convert (measurableSet_lt measurable_const h1).diff h2 using 1
  ext z
  simp only [cutLost,mem_ofPred_eq,Set.mem_sdiff]
  exact ⟨fun h => ⟨h.1,fun k => h.2 k.2⟩,fun h => ⟨h.1,fun k => h.2 ⟨weight_sample X h.1,k⟩⟩⟩

/-- Off the set a cut with weight has its witnesses. -/
lemma cutLost_off (hG : GoodSetP X.law X.N X.B hor good) {o : Cut} {ω : S}
    (h : (o,ω) ∉ cutLost X hor good n l t) (h0 : 0 ≤ o.1) (h1 : o.1 ≤ hor n)
    (hw : 0 < ((stickyFamily X hor good).sample n l).weight o ω) :
    PathsAt (X.N ω) (X.B ω) (hor n) l o t := by
  obtain ⟨⟨q,hq⟩,h3,h4⟩ : Valued (X.N ω) (X.B ω) (hor n) l t o := not_not.mp fun k => h ⟨hw,k⟩
  exact paths_of_values (hG.2.2.1 ω (weight_sample X hw)) (by linarith) h0 ⟨q,hq⟩ h3 h4

/-- The set is null at almost every cut, off an event with witnesses at almost every cut. -/
lemma cutLost_null (hG : GoodSetP X.law X.N X.B hor good) (h0 : 0 ≤ hor n) {E : Set S}
    (hE : MeasurableSet E)
    (h : ∀ ω ∉ E, ∀ᵐ o ∂(stickyFamily X hor good).ν n,
      0 < ((stickyFamily X hor good).sample n l).weight o ω →
        PathsAt (X.N ω) (X.B ω) (hor n) l o t) (B : Set Cut) :
    ∀ᵐ o ∂((stickyFamily X hor good).ν n).restrict B,
      X.law {ω | (o,ω) ∈ cutLost X hor good n l t ∧ ω ∉ E} = 0 := by
  set ν := (stickyFamily X hor good).ν n with hν
  have hm : MeasurableSet (cutLost X hor good n l t ∩ {z | z.2 ∉ E}) :=
    (cutLost_meas X hG h0).inter (hE.compl.preimage measurable_snd)
  have hs : SFinite ν := by
    change SFinite (cuts _ _)
    unfold cuts
    infer_instance
  have hz : (ν.prod X.law) (cutLost X hor good n l t ∩ {z | z.2 ∉ E}) = 0 := by
    rw [Measure.prod_apply_symm hm]
    refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun ω => ?_)
    by_cases hω : ω ∈ E
    · have : (fun o => (o,ω)) ⁻¹' (cutLost X hor good n l t ∩ {z | z.2 ∉ E}) = ∅ := by
        ext o; simp [hω]
      simp only [this,measure_empty]; rfl
    · refine measure_mono_null (fun o ho => ?_) (ae_iff.mp (h ω hω))
      intro k
      obtain ⟨k1,k2,k3,-⟩ := k ho.1.1
      exact ho.1.2 ⟨rational_price k1,k2,k3⟩
  exact ae_restrict_of_ae ((Measure.measure_prod_null hm).mp hz)

/-- The samples that are discarded, before the measurable hull is taken. T is the sticky horizon,
As the tolerance and w₁ the distance of the two tight lists. -/
def optionsBad (hor : ℕ → ℝ) (good : Set S) (n : ℕ) (l : Ordered.Offers) (T As w₁ : ℝ) : Set S :=
  goodᶜ ∪ reachFar X hor good n l ∪ {ω | ¬ FlatAt X T (Real.log (2 + n) ^ 3) ω} ∪
    {ω | ¬ ∀ᵐ o ∂(stickyFamily X hor good).ν n,
      0 < ((stickyFamily X hor good).sample n l).weight o ω →
        PathsAt (X.N ω) (X.B ω) (hor n) l o ((5 * Real.log (2 + n) ^ 3 + 5) / X.d)} ∪
    {ω | ¬ Tight (X.N ω) (X.B ω) (hor n).toNNReal (As / X.d) w₁ l} ∪
    {ω | ¬ Tight (X.N ω) (X.B ω) (hor n).toNNReal (As / X.d) w₁ (single l)}

lemma optionsBad_off {T As w₁ : ℝ} {ω : S} (h : ω ∉ optionsBad X hor good n l T As w₁) :
    ω ∈ good ∧ ω ∉ reachFar X hor good n l ∧ FlatAt X T (Real.log (2 + n) ^ 3) ω ∧
      (∀ᵐ o ∂(stickyFamily X hor good).ν n,
        0 < ((stickyFamily X hor good).sample n l).weight o ω →
          PathsAt (X.N ω) (X.B ω) (hor n) l o ((5 * Real.log (2 + n) ^ 3 + 5) / X.d)) ∧
      Tight (X.N ω) (X.B ω) (hor n).toNNReal (As / X.d) w₁ l ∧
      Tight (X.N ω) (X.B ω) (hor n).toNNReal (As / X.d) w₁ (single l) := by
  simp only [optionsBad,mem_union,not_or,mem_compl_iff,mem_ofPred_eq,not_not] at h
  obtain ⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩ := h
  exact ⟨h1,h2,h3,h4,h5,h6⟩

end Pairs

/-- The discarded event has probability at most n^(-c₃), with c₃ = min(1, c₁)/2 and c₁ the
exponent of the two tight lists. -/
theorem event_small (HG : CutGradients.{v}) (HW : CutWitness.{v}) {c₁ C : ℝ} (hc₁ : 0 < c₁)
    (hC : 1 ≤ C) {ζ : ℝ} (hζ : 0 < ζ) (hζ' : ζ < 1/2) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (hor : ℕ → ℝ)
      (good : Set S), GoodSetP X.law X.N X.B hor good → ∀ n : ℕ, n₀ ≤ n →
        X.α * hor n = (n:ℝ) ^ (1 + ζ) → ∀ l : Ordered.Offers, StartsIn ((n:ℝ) ^ (1 + ζ)) l →
          ∀ As w₁ : ℝ,
            X.law {ω | ¬ Tight (X.N ω) (X.B ω) (hor n).toNNReal (As / X.d) w₁ l} ≤
              ENNReal.ofReal (C * ((n:ℝ) ^ (1 + ζ)) ^ (-c₁)) →
            X.law {ω | ¬ Tight (X.N ω) (X.B ω) (hor n).toNNReal (As / X.d) w₁ (single l)} ≤
              ENNReal.ofReal (C * ((n:ℝ) ^ (1 + ζ)) ^ (-c₁)) →
            5 * Real.log (2 + n) ^ 3 + 5 ≤ Real.log (2 + n) ^ 4 ∧
            X.law.real (optionsBad X hor good n l ((n:ℝ) ^ (1 + ζ)) As w₁) ≤
              (n:ℝ) ^ (-(min 1 c₁ / 2)) := by
  obtain ⟨G,g,hG0,hg0,HG⟩ := HG
  obtain ⟨n₁,hn₁,h₁⟩ := CutWitness.threshold (C₀ := 4) (J := 1) hG0 hg0 (by norm_num) one_pos
  obtain ⟨n₂,-,h₂⟩ := HW 4 1 (by norm_num) one_pos
  obtain ⟨n₃,-,h₃⟩ := far_sites.{v} (J := 1) hζ hζ'
  set k := min 1 c₁ with hk
  have k0 : 0 < k := lt_min one_pos hc₁
  obtain ⟨n₄,h₄⟩ := eventually_atTop.mp (((tendsto_rpow_atTop (half_pos k0)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (3 + 2 * C))
  refine ⟨max (max n₁ n₂) (max n₃ n₄),hn₁.trans ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  intro S _ X hor good hG n hn hhor l hl As w₁ t1 t2
  simp only [max_le_iff] at hn
  obtain ⟨⟨m1,m2⟩,m3,m4⟩ := hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn₁.trans m1
  have hn0 : (0:ℝ) < n := by linarith
  have up {x y : ℝ} (h : x ≤ y) : (n:ℝ) ^ x ≤ (n:ℝ) ^ y := Real.rpow_le_rpow_of_exponent_le hn1 h
  set T := (n:ℝ) ^ (1 + ζ) with hT
  have hnT : (n:ℝ) ≤ T := (Real.rpow_one (n:ℝ)).symm.trans_le (up (by linarith))
  have hT4 : T ≤ (n:ℝ) ^ (4:ℝ) := up (by linarith)
  obtain ⟨e1,e2,e3,-,e5⟩ := h₁ n m1 T hnT hT4
  refine ⟨e3,?_⟩
  -- one power for every part
  have one : (n:ℝ) ^ (-1:ℝ) ≤ (n:ℝ) ^ (-k) := up (neg_le_neg (min_le_left _ _))
  have tight : C * T ^ (-c₁) ≤ C * (n:ℝ) ^ (-k) := by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [hT,← Real.rpow_mul hn0.le]
    refine up ?_
    have : k ≤ c₁ := min_le_right _ _
    nlinarith
  have p0 : X.law.real goodᶜ ≤ 0 := by
    have : X.law goodᶜ = 0 := ae_iff.mp hG.2.1
    rw [measureReal_def,this,ENNReal.toReal_zero]
  have p1 := (h₃ S X hor good hG n m3 hhor l (hhor ▸ hl)).2.1.trans one
  have p2 : X.law.real {ω | ¬ FlatAt X T (Real.log (2 + n) ^ 3) ω} ≤ (n:ℝ) ^ (-k) := by
    refine (measureReal_mono ?_).trans
      ((HG S X T 32 (CutWitness.scaleW n) (by linarith) (by norm_num) e1).trans ?_)
    · intro ω hω k'
      exact hω fun s hs x x' hx hxx => (k' s hs x x' hx hxx).trans e2
    · have : 0 ≤ 300 * (1 + T) * Real.exp (-3 * T) := by positivity
      linarith
  have p3 := (h₂ S X hor good hG n m2 (hhor ▸ hnT) (hhor ▸ hT4) l (hhor ▸ hl)).trans one
  have p3' : X.law.real {ω | ¬ ∀ᵐ o ∂(stickyFamily X hor good).ν n,
      0 < ((stickyFamily X hor good).sample n l).weight o ω →
        PathsAt (X.N ω) (X.B ω) (hor n) l o ((5 * Real.log (2 + n) ^ 3 + 5) / X.d)} ≤
      (n:ℝ) ^ (-k) := by
    refine (measureReal_mono ?_).trans p3
    intro ω hω k'
    exact hω (Eventually.mono k' fun o h hw => (h hw).2.2.2)
  have p4 := (ENNReal.toReal_le_of_le_ofReal (by positivity) t1).trans tight
  have p5 := (ENNReal.toReal_le_of_le_ofReal (by positivity) t2).trans tight
  have total : X.law.real (optionsBad X hor good n l T As w₁) ≤ (3 + 2 * C) * (n:ℝ) ^ (-k) := by
    refine (measureReal_union_le _ _).trans ?_
    refine (add_le_add ((measureReal_union_le _ _).trans (add_le_add
      ((measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le _ _).trans
        (add_le_add ((measureReal_union_le _ _).trans (add_le_add p0 p1)) p2)) p3')) p4)) p5).trans
      (le_of_eq (by ring))
  refine total.trans ?_
  calc _ ≤ (n:ℝ) ^ (k/2) * (n:ℝ) ^ (-k) :=
        mul_le_mul_of_nonneg_right (h₄ n m4) (Real.rpow_nonneg hn0.le _)
    _ = (n:ℝ) ^ (-(k/2)) := by
        rw [← Real.rpow_add hn0]
        congr 1
        ring

end TetrominoDeposition.Mix
