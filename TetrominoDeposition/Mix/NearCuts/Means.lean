/-
Le Chen. The two means that P:mix-u-x uses (`Mix/CutMassTarget.lean`,
unit D12) from E:mix-66 and E:mix-67 (`Mix/NearCutsTarget.lean`). The price weight is at most
the first norm of the total weight, and the meeting weight is the mean of the total of the
meeting weights.
-/
module

public import TetrominoDeposition.Mix.NearCutsTarget
public import TetrominoDeposition.Mix.CutMassTarget

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Mix.NearCuts

open Ages (Diagram)
open Exchange

universe u

lemma ofReal_integral_le {T : Type*} [MeasurableSpace T] (m : Measure T) {g : T → ℝ}
    (hg : ∀ t, 0 ≤ g t) :
    ENNReal.ofReal (∫ t, g t ∂m) ≤ ∫⁻ t, ENNReal.ofReal (g t) ∂m := by
  by_cases h : AEStronglyMeasurable g m
  · rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hg) h]
    exact ENNReal.ofReal_toReal_le
  · rw [integral_undef fun k => h k.1, ENNReal.ofReal_zero]
    exact bot_le

section
variable {S : Type u} [MeasurableSpace S] (X : Diagram S)

lemma facts (h : PriceIdentitiesParam.{u}) {hor : ℕ → ℝ} (h0 : ∀ n, 0 ≤ hor n) {good : Set S}
    (hG : GoodSetP X.law X.N X.B hor good) (n : ℕ) (l : Ordered.Offers) :
    ((stickyFamily X hor good).sample n l).Regular ∧
      ∀ (o : Cut) (ω : S), ((stickyFamily X hor good).sample n l).meeting o ω ≤ 2 :=
  (h hor (fun _ => 0) 0 (stickySlack X.α hor) (stickySites X.α hor) (X.α : ℝ)⁻¹ (inv_pos.2 X.pos) h0
    X.α X.pos S X.law X.N X.B good X.clocks hG).2.2.2.2.2 n l

lemma pnn {s : Sample S} (r : s.Regular) (o : Cut) (ω : S) : 0 ≤ s.price o ω :=
  (r.capped_nonneg 1 o ω one_pos).trans (r.capped_le 1 o ω one_pos)

lemma price_le {hor : ℕ → ℝ} {good : Set S} {n : ℕ} {l : Ordered.Offers}
    (r : ((stickyFamily X hor good).sample n l).Regular) :
    ENNReal.ofReal (priceTotal X hor good n l) ≤
      lpSize X.law 1 (stickyMass X (stickyFamily X hor good) n
        ((stickyFamily X hor good).sample n l) univ) := by
  set F := stickyFamily X hor good
  set s := F.sample n l
  have : SFinite (F.ν n) := by unfold PFamily.ν cuts; infer_instance
  have jm : Measurable fun p : Cut × S => ENNReal.ofReal (stickyWeight X s p.1 p.2) :=
    ((r.price.const_mul _).add r.meeting).ennreal_ofReal
  have e : priceTotal X hor good n l = ∫ o, ∫ ω, X.α * s.price o ω ∂X.law ∂F.ν n := by
    simp only [integral_const_mul]; rfl
  rw [e]
  refine (ofReal_integral_le _ fun o =>
    integral_nonneg fun ω => mul_nonneg X.pos.le (pnn r o ω)).trans ?_
  refine (lintegral_mono fun o =>
    ofReal_integral_le _ fun ω => mul_nonneg X.pos.le (pnn r o ω)).trans ?_
  refine (lintegral_mono fun o => lintegral_mono fun ω => ENNReal.ofReal_le_ofReal
    (le_add_of_nonneg_right (r.meeting_nonneg o ω) : _ ≤ stickyWeight X s o ω)).trans ?_
  rw [lintegral_lintegral_swap jm.aemeasurable]
  simp only [lpSize, stickyMass, Measure.restrict_univ, ENNReal.rpow_one, div_one]
  exact le_rfl

lemma meet_eq (hor : ℕ → ℝ) (good : Set S) (n : ℕ) (l : Ordered.Offers)
    (r : ((stickyFamily X hor good).sample n l).Regular)
    (c : ∀ (o : Cut) (ω : S), ((stickyFamily X hor good).sample n l).meeting o ω ≤ 2) :
    meetTotal X hor good n l = (∫⁻ ω, ∫⁻ o, ENNReal.ofReal
      (((stickyFamily X hor good).sample n l).meeting o ω)
        ∂(stickyFamily X hor good).ν n ∂X.law).toReal := by
  set F := stickyFamily X hor good
  set s := F.sample n l
  have : SFinite (F.ν n) := by unfold PFamily.ν cuts; infer_instance
  have jm : Measurable fun p : Cut × S => ENNReal.ofReal (s.meeting p.1 p.2) :=
    r.meeting.ennreal_ofReal
  rw [← lintegral_lintegral_swap jm.aemeasurable]
  have e (o : Cut) : ∫ ω, s.meeting o ω ∂X.law =
      (∫⁻ ω, ENNReal.ofReal (s.meeting o ω) ∂X.law).toReal :=
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun ω => r.meeting_nonneg o ω)
      (r.meeting.comp measurable_prodMk_left).aestronglyMeasurable
  have top (o : Cut) : ∫⁻ ω, ENNReal.ofReal (s.meeting o ω) ∂X.law < ⊤ :=
    (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (c o ω)).trans_lt (by simp)
  change ∫ o, ∫ ω, s.meeting o ω ∂X.law ∂F.ν n = _
  simp only [e]
  exact integral_toReal jm.lintegral_prod_right'.aemeasurable (.of_forall top)

lemma horizon {ζ : ℝ} (h0 : 0 < ζ) (h1 : ζ < 1/2) {n : ℕ} (hn : 1 ≤ n) :
    X.α * stickyHor X ζ n = (n:ℝ) ^ (1 + ζ) ∧ (n:ℝ) ≤ X.α * stickyHor X ζ n ∧
      X.α * stickyHor X ζ n ≤ (n:ℝ) ^ (4:ℝ) := by
  have e : X.α * stickyHor X ζ n = (n:ℝ) ^ (1 + ζ) := mul_div_cancel₀ _ X.pos.ne'
  have r1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨e, ?_, ?_⟩ <;> rw [e]
  · conv_lhs => rw [← Real.rpow_one (n:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le r1 (by linarith)
  · exact Real.rpow_le_rpow_of_exponent_le r1 (by linarith)

lemma hor_nonneg (ζ : ℝ) (n : ℕ) : 0 ≤ stickyHor X ζ n :=
  div_nonneg (by positivity) X.pos.le

end

lemma lists_of_allowed {n W g : ℝ} {l : Ordered.Offers} (h : l.allowed n W g) :
    CutLists 4 (1/4) n W g l :=
  ⟨h.1, fun i => ⟨(h.2 i).1, by linarith [(h.2 i).2.1], (h.2 i).2.2⟩⟩

/-- **D12's first mean follows from D3.** -/
theorem mass_of (hr : UniformPowerRatio.{u}) (hp : PriceIdentitiesParam.{u})
    (h : UniformCutWeights.{u}) : UniformCutMass.{u} := by
  obtain ⟨a,b,R,t₀,hr⟩ := hr
  have g0 : 0 < gapPower a b := lt_min hr.1 (by linarith [hr.2.2.1])
  intro ζ z0 z1
  refine ⟨gapPower a b / 4, by positivity, fun ε hε => ?_⟩
  obtain ⟨M,hM,h⟩ := (h a b R t₀ hr 4 (by norm_num)).1 1 ε le_rfl hε
  obtain ⟨n₀,h1,h⟩ := h (1/4) (by norm_num)
  refine ⟨M,n₀,by linarith,fun S _ X good hG n A hn hA l hl => ?_⟩
  obtain ⟨-,b1,b2⟩ := horizon X z0 z1 (h1.trans hn)
  have k := h S X _ good hG n hn b1 b2 A hA _ ⟨by positivity,le_rfl⟩ l (lists_of_allowed hl)
  have := (price_le X (facts X hp (hor_nonneg X ζ) hG n l).1).trans k
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 this

/-- **D12's second mean follows from D3**, with C = 1 and b = 4 δ. -/
theorem meeting_of (hr : UniformPowerRatio.{u}) (hp : PriceIdentitiesParam.{u})
    (h : UniformLateCuts.{u}) : UniformCutMeeting.{u} := by
  obtain ⟨a,b,R,t₀,hr⟩ := hr
  have g0 : 0 < gapPower a b := lt_min hr.1 (by linarith [hr.2.2.1])
  intro ζ z0 z1
  obtain ⟨δ,hδ,h⟩ := h ζ ⟨z0,z1⟩
  obtain ⟨n₀,h1,h⟩ := (h a b R t₀ hr 4 (by norm_num)).1 (1/4) (by norm_num)
  refine ⟨gapPower a b * ζ / 8,4*δ,1,n₀,by positivity,by positivity,one_pos,
    fun S _ X good hG n A hn hA l hl => ?_⟩
  obtain ⟨e,b1,b2⟩ := horizon X z0 z1 (h1.trans hn)
  obtain ⟨-,lo,up⟩ :=
    h S X _ good hG n hn b1 b2 A hA _ ⟨by positivity,le_rfl⟩ l (lists_of_allowed hl) e
  obtain ⟨r,c⟩ := facts X hp (hor_nonneg X ζ) hG n l
  rw [meet_eq X _ good n l r c]
  have fin := ne_top_of_le_ne_top ENNReal.one_ne_top up
  refine ⟨by simpa using ENNReal.toReal_mono ENNReal.one_ne_top up, ?_⟩
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin,ENNReal.ofReal_ne_top⟩) lo
  rw [ENNReal.toReal_add fin ENNReal.ofReal_ne_top, ENNReal.toReal_one,
    ENNReal.toReal_ofReal (by positivity)] at this
  linarith

end TetrominoDeposition.Mix.NearCuts
