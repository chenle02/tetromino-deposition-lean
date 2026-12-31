/-
Le Chen. Proof: L:mix-cut-late (E:mix-67) from the common site (D8), the
witnesses at a cut (D2), the meeting identity (D1) and L:mix-cut-mass. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.NearCuts.Total
public import TetrominoDeposition.Mix.SpeedModel
import TetrominoDeposition.Ring.Join.Coins

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Mix.NearCuts

open Ages (Diagram)
open Exchange Shells
open Cell.Chord (Film frames flags)
open Graphical (Time)

/-! ### The common site for the clocks of a diagram -/

/-- A copy of a diagram on films, in any universe, whose film controls the slab of the clocks. -/
theorem slab_copy.{v} {S : Type v} [MeasurableSpace S] (X : Diagram S) :
    ∃ Y : Diagram (ULift.{v} Film), Y.α = X.α ∧ Y.speed = X.speed ∧
      ∀ (hor : Time) (W β : ℝ), X.law {ω | ¬ GoodSlab (X.N ω) (X.B ω) hor W β} ≤
        (Y.law.prod Y.law) {w | ¬ Selected.Together hor W β (film Y w)} := by
  obtain ⟨ρ,hp,hr,-⟩ := Cell.Chord.build_model X.clocks
  let e : ULift.{v} Film ≃ᵐ Film := MeasurableEquiv.ulift
  have he : MeasurePreserving e (ρ.map e.symm) ρ :=
    (e.symm.measurable.measurePreserving ρ).symm e.symm
  have hprob : IsProbabilityMeasure (ρ.map e.symm) :=
    (Measure.isProbabilityMeasure_map_iff e.symm.measurable.aemeasurable).mpr inferInstance
  have hc := Ring.Join.pull_marked hr he
  let Y : Diagram (ULift.{v} Film) := ⟨X.α,X.pos,ρ.map e.symm,hprob,frames ∘ e,flags ∘ e,hc⟩
  refine ⟨Y,rfl,?_,fun hor W β => ?_⟩
  · funext u
    change Cell.velocity Y.law Y.N (Cell.marks ∘ Y.B) (u / X.d) / X.d - X.drift =
      Cell.velocity X.law X.N (Cell.marks ∘ X.B) (u / X.d) / X.d - X.drift
    rw [Cell.Chord.velocity_model X.clocks hr,Cell.Chord.velocity_model Y.clocks hr]
  · refine (clock_slab X.clocks hr hor W β).trans_eq ?_
    have h2 : MeasurePreserving (e.prodCongr e) ((ρ.map e.symm).prod (ρ.map e.symm)) (ρ.prod ρ) :=
      he.prod he
    exact (h2.measure_preimage_equiv _).symm

/-- The scale depends on the speed alone. -/
lemma scale_copy {S S' : Type*} [MeasurableSpace S] [MeasurableSpace S'] {X : Diagram S}
    {Y : Diagram S'} (h : Y.speed = X.speed) {s A : ℝ} (hA : IsScale X s A) : IsScale Y s A := by
  unfold IsScale at hA ⊢
  rwa [h]

/-- The scale after half of the extra power contains all lists. -/
lemma late_room (hs : UniformScale.{v}) {a b R t₀ : ℝ} (h : PowerRatioWith.{v} a b R t₀)
    {C₀ ζ : ℝ} (hζ : 0 < ζ) : ∀ᶠ n : ℕ in atTop, ∀ (S : Type v) [MeasurableSpace S]
      (X : Diagram S) (A : ℝ), IsScale X n A → ∃ Ar : ℝ, IsScale X ((n : ℝ) ^ (1 + ζ/2)) Ar ∧
        ∀ g ≤ gapPower a b * ζ / 8, C₀ * (n : ℝ) ^ g * A ^ 2 ≤ Ar ^ 2 := by
  obtain ⟨_,_,s₀,_,_,h1,hs⟩ := hs
  obtain ⟨-,hηa,-⟩ := gap_pos h
  obtain ⟨ha,-,-,hR,ht,h⟩ := h
  have he : 0 < a * ζ / 2 := by positivity
  filter_upwards [const_power (C₀ * R ^ 2) he,eventually_ge_atTop ⌈max s₀ t₀⌉₊] with n hn hnr
  intro S _ X A hA
  have hrn : max s₀ t₀ ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hnr)
  have hn1 : (1 : ℝ) ≤ n := h1.trans ((le_max_left _ _).trans hrn)
  have hn0 : (0 : ℝ) < n := by linarith
  have hle : (n : ℝ) ≤ (n : ℝ) ^ (1 + ζ/2) := by
    conv_lhs => rw [← Real.rpow_one (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  obtain ⟨⟨Ar,hAr,-⟩,-⟩ := hs S X _ (((le_max_left _ _).trans hrn).trans hle)
  refine ⟨Ar,hAr,fun g hg => ?_⟩
  have hA0 : 0 < A := by linarith [hA.1]
  have hq := (h S X n _ A Ar ((le_max_right _ _).trans hrn) hle hA hAr).1
  have hdiv : (n : ℝ) ^ (1 + ζ/2) / n = (n : ℝ) ^ (ζ/2) := by
    rw [Real.rpow_add hn0,Real.rpow_one,mul_div_cancel_left₀ _ hn0.ne']
  rw [hdiv,← Real.rpow_mul hn0.le,le_div_iff₀ hA0] at hq
  have hR0 : 0 < R := by linarith
  have hsq := pow_le_pow_left₀ (by positivity) hq 2
  refine le_trans ?_ hsq
  have e : ((n : ℝ) ^ (ζ/2 * a)) ^ 2 = (n : ℝ) ^ (a * ζ / 2) * (n : ℝ) ^ (a * ζ / 2) := by
    rw [sq]
    congr 2 <;> ring
  have hg' : (n : ℝ) ^ g ≤ (n : ℝ) ^ (a * ζ / 2) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by nlinarith)
  rw [mul_pow,div_pow,e]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg A)
  rw [le_div_iff₀ (by positivity)]
  calc C₀ * (n : ℝ) ^ g * R ^ 2 = C₀ * R ^ 2 * (n : ℝ) ^ g := by ring
    _ ≤ _ := mul_le_mul hn hg' (by positivity) (by positivity)

/-! ### The late event -/

variable {C₀ c₀ a b R t₀ : ℝ}

/-- The exceptional event of the lemma. -/
def lateBad {S : Type*} [MeasurableSpace S] (X : Diagram S) (F : PFamily S) (n : ℕ)
    (s : Sample S) : Set S :=
  {ω | ω ∉ s.meets ∨ ¬ ∀ᵐ o ∂F.ν n, F.N n / 2 ≤ o.1 → stickyWeight X s o ω = 0}

/-- Off the common-site event and the event of the witnesses there is no late weight. -/
lemma late_sub {S : Type*} [MeasurableSpace S] (X : Diagram S) {hor : ℕ → ℝ} {good : Set S}
    (hG : GoodSetP X.law X.N X.B hor good) {n : ℕ} (h0 : 0 < hor n) {l : Ordered.Offers}
    {W β : ℝ} (hl : StartsIn W l) (hβ : (5 * Real.log (2 + n) ^ 3 + 5) / X.d ≤ β) {ω : S}
    (hω : ω ∈ good) (h1 : GoodSlab (X.N ω) (X.B ω) (hor n).toNNReal W β)
    (h2 : ω ∉ wrong X hor good n l) :
    ω ∉ lateBad X (stickyFamily X hor good) n ((stickyFamily X hor good).sample n l) := by
  have hs := regular X hG h0.le l
  have hh : ((hor n).toNNReal : ℝ) = hor n := Real.coe_toNNReal _ h0.le
  have hh0 : (0 : ℝ) < (hor n).toNNReal := by rwa [hh]
  obtain ⟨Y,hY,hT⟩ := h1
  have hgood := hG.2.2.1 ω hω
  have hwin : ∀ k, l.site k ∈ siteWindow 0 W := fun k => by
    change |(l.site k : ℝ) - 0| ≤ W
    rw [sub_zero]; exact (hl.2 k).2
  have hwj : l.j ∈ siteWindow 0 W := by
    change |(l.j : ℝ) - 0| ≤ W
    rw [sub_zero]; exact hl.1
  rintro (hbad | hbad)
  · refine hbad ⟨hω,?_⟩
    have := winners_meet hgood hY hh0 hT hwin hwj
    rwa [hh] at this
  · refine hbad ?_
    filter_upwards [not_not.1 h2,cuts_range X.α (hor n)] with o ho hr hlate
    refine le_antisymm (sticky_nonpos X hs fun hpos => ?_) (sticky_nonneg X hs o ω)
    have hP := (ho hpos).2.2.2
    rw [← hh] at hP hr
    have hlate' : ((hor n).toNNReal : ℝ) / 2 ≤ o.1 := by rw [hh]; exact hlate
    exact no_late_cut hgood hY hh0 hT hβ hwin hwj hlate' hr.2.le hP

/-- The late event has small probability, from one size on. -/
lemma late_ev.{v} (hs : UniformScale.{v}) (hW : CutWitness.{v}) (hC : UniformCommon.{v})
    {ζ : ℝ} (hζ : ζ ∈ Ioo (0:ℝ) (1/2)) : ∃ δ : ℝ, 0 < δ ∧
    ∀ a b R t₀ : ℝ, PowerRatioWith.{v} a b R t₀ → ∀ C₀ : ℝ, 2 ≤ C₀ → ∀ c₀ : ℝ,
      ∀ᶠ n : ℕ in atTop, AtLists.{v} C₀ c₀ (gapPower a b * ζ / 8) n fun _ _ X F n s =>
        X.α * F.N n = (n : ℝ) ^ (1 + ζ) →
          X.law (lateBad X F n s) ≤ ENNReal.ofReal ((n : ℝ) ^ (-(4 * δ))) := by
  obtain ⟨hζ0,hζ1⟩ := hζ
  have hκ : ζ/(2+2*ζ) ∈ Ioo (0:ℝ) (1/2) :=
    ⟨by positivity,by rw [div_lt_div_iff₀ (by positivity) two_pos]; linarith⟩
  obtain ⟨ε,c,C,T₀,hε,hc,hC1,-,hT⟩ := hC _ hκ
  set m := min c 1 with hm
  have hm0 : 0 < m := lt_min hc one_pos
  refine ⟨m/8,by positivity,fun a b R t₀ hr C₀ hC₀ c₀ => ?_⟩
  have htop : Tendsto (fun n : ℕ => (n:ℝ)^(1+ζ)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  filter_upwards [htop.eventually_ge_atTop T₀,witness_ev (C₀ := C₀) hW (by linarith) one_pos,
    starts_room hs hr (C₀ := C₀) (by linarith),late_room hs hr (C₀ := C₀) hζ0,
    slack_room ((3 : ℕ) : ℝ) hζ0 hε,const_power (C + 1) (half_pos hm0),eventually_ge_atTop 1]
    with n hnT hW hroom hlate hslack hconst hn
  intro S _ X hor good hG h1 h2 A hA g hg l hl hprem
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  have hα := X.pos
  have hd := CutWitness.root_pos X
  obtain ⟨hη,-⟩ := gap_pos hr
  have hprem : X.α * hor n = (n : ℝ) ^ (1 + ζ) := hprem
  have hT0 : 0 < X.α * hor n := by linarith
  have hh : 0 < hor n := pos_of_mul_pos_right hT0 hα.le
  have hst : StartsIn (X.α * hor n) l :=
    lists_start hl ((hroom S X A hA g ⟨hg.1,hg.2.trans (by nlinarith)⟩).trans h1) hT0.le
  obtain ⟨Ar,hAr,hbig⟩ := hlate S X A hA
  have hwin : StartsIn (Ar ^ 2) l := lists_start hl (hbig g hg.2) (sq_nonneg _)
  -- the common site
  obtain ⟨Y,hYα,hYs,hY⟩ := slab_copy X
  have hYd : Y.d = X.d := by unfold Diagram.d; rw [hYα]
  have hscale : ((n:ℝ)^(1+ζ))^(1-ζ/(2+2*ζ)) = (n:ℝ)^(1+ζ/2) := by
    rw [← Real.rpow_mul n0.le]
    congr 1
    field_simp
    ring
  have p1 := hT _ Y _ Ar hnT (by rw [hscale]; exact scale_copy hYs hAr)
  have hdiv : (n : ℝ) ^ (1 + ζ) / Y.α = (hor n).toNNReal := by
    rw [Real.coe_toNNReal _ hh.le,hYα,← hprem,mul_div_cancel_left₀ _ hα.ne']
  rw [hdiv,hYd] at p1
  have p1' : X.law {ω | ¬ GoodSlab (X.N ω) (X.B ω) (hor n).toNNReal (Ar ^ 2)
      (((n:ℝ)^(1+ζ))^ε / X.d)} ≤ ENNReal.ofReal (C * (n : ℝ) ^ (-m)) := by
    refine (hY _ _ _).trans ?_
    rw [← ENNReal.ofReal_toReal (measure_ne_top (Y.law.prod Y.law) _)]
    refine ENNReal.ofReal_le_ofReal (p1.trans (mul_le_mul_of_nonneg_left ?_ (by linarith)))
    rw [← Real.rpow_mul n0.le]
    refine Real.rpow_le_rpow_of_exponent_le n1 ?_
    have := min_le_left c 1
    nlinarith
  have p2 : X.law (wrong X hor good n l) ≤ ENNReal.ofReal ((n : ℝ) ^ (-m)) :=
    (hW S X hor good hG h1 h2 l hst).trans (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_le n1 (neg_le_neg (min_le_right c 1))))
  have hβ : (5 * Real.log (2 + n) ^ 3 + 5) / X.d ≤ ((n:ℝ)^(1+ζ))^ε / X.d := by
    rw [Real.rpow_natCast] at hslack
    gcongr
  calc _ ≤ X.law ({ω | ¬ GoodSlab (X.N ω) (X.B ω) (hor n).toNNReal (Ar ^ 2)
        (((n:ℝ)^(1+ζ))^ε / X.d)} ∪ wrong X hor good n l) := by
        refine measure_mono_ae ?_
        filter_upwards [hG.2.1] with ω hω hbad
        by_contra hno
        rw [mem_union,not_or] at hno
        exact late_sub X hG hh hwin hβ hω (not_not.1 hno.1) hno.2 hbad
    _ ≤ ENNReal.ofReal (C * (n : ℝ) ^ (-m)) + ENNReal.ofReal ((n : ℝ) ^ (-m)) :=
        (measure_union_le _ _).trans (add_le_add p1' p2)
    _ = ENNReal.ofReal ((C + 1) * (n : ℝ) ^ (-m)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
    _ ≤ ENNReal.ofReal ((n : ℝ) ^ (m/2) * (n : ℝ) ^ (-m)) := by gcongr
    _ = _ := by
        rw [← Real.rpow_add n0]
        congr 2
        ring

/-- The meeting weights have total mean the probability of a meeting. -/
lemma meeting_mean {S : Type*} [MeasurableSpace S] (X : Diagram S) {hor : ℕ → ℝ} {good : Set S}
    (hG : GoodSetP X.law X.N X.B hor good) {n : ℕ} (h0 : 0 ≤ hor n) {l : Ordered.Offers}
    (hl : ∀ k, l.site k < l.j) :
    ∫⁻ ω, ∫⁻ o, ENNReal.ofReal (((stickyFamily X hor good).sample n l).meeting o ω)
      ∂(stickyFamily X hor good).ν n ∂X.law =
        X.law ((stickyFamily X hor good).sample n l).meets :=
  PriceIdentity.D1.meeting_lhs_eq_of_totalCountP (horFn := fun _ => hor n) (W := 0) (g := 0)
    (slackCap := stickySlack X.α hor) (siteCap := stickySites X.α hor) (cell := (X.α : ℝ)⁻¹)
    X.clocks (good_const X hG n) (fun _ => h0) n l
    (PriceIdentity.D1.firstMeetingCountP_at (good_const X hG n) (hor n) h0 l hl)

/-- The late weight, from the moment of order 2p of the total weight. -/
lemma late_weight.{v} {δ ζ : ℝ} (hδ : 0 < δ) (hζ : ζ ∈ Ioo (0:ℝ) (1/2))
    (hM : UniformCutWeights.{v}) (hr : PowerRatioWith.{v} a b R t₀) (hC : 2 ≤ C₀)
    (hE : ∀ c₀ : ℝ, ∀ᶠ n : ℕ in atTop,
      AtLists.{v} C₀ c₀ (gapPower a b * ζ / 8) n fun _ _ X F n s =>
        X.α * F.N n = (n : ℝ) ^ (1 + ζ) →
          X.law (lateBad X F n s) ≤ ENNReal.ofReal ((n : ℝ) ^ (-(4 * δ))))
    {p : ℝ} (hp : 1 ≤ p) : ∃ M : ℝ, 1 ≤ M ∧ ∀ c₀ : ℝ, 0 < c₀ → ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ForLists.{v} C₀ c₀ (gapPower a b * ζ / 8) n₀ fun _ _ X F n s =>
        X.α * F.N n = (n : ℝ) ^ (1 + ζ) →
          lpSize X.law p (stickyMass X F n s {o | F.N n / 2 ≤ o.1}) ≤
            ENNReal.ofReal (M * (n : ℝ) ^ (-(δ / p))) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨M,hM1,hM⟩ := (hM a b R t₀ hr C₀ hC).1 (2*p) (δ/p) (by linarith) (by positivity)
  have hM0 : 0 < M := by linarith
  obtain ⟨hη,-⟩ := gap_pos hr
  refine ⟨M,hM1,fun c₀ hc => lists_of_ev ?_⟩
  filter_upwards [hE c₀,ev_of_lists (hM c₀ hc),eventually_ge_atTop 1] with n hE hM hn
  intro S _ X hor good hG h1 h2 A hA g hg l hl hprem
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  have hh : 0 ≤ hor n := (pos_of_mul_pos_right (by linarith) X.pos.le).le
  have hE := hE S X hor good hG h1 h2 A hA g hg l hl hprem
  have hM := moment_le (by linarith) (by positivity) (hM S X hor good hG h1 h2 A hA g
    ⟨hg.1,hg.2.trans (by nlinarith [hζ.2])⟩ l hl)
  have hs := regular X hG hh l
  have e1 : (M * (n : ℝ) ^ (δ/p)) ^ (2*p) = M ^ (2*p) * (n : ℝ) ^ (2*δ) := by
    rw [Real.mul_rpow hM0.le (by positivity),← Real.rpow_mul n0.le]
    congr 2
    field_simp
  rw [e1] at hM
  refine lpSize_le hp (by positivity) ((zero_off X.law
    (U := stickyMass X _ n _ univ) (E := lateBad X (stickyFamily X hor good) n
      ((stickyFamily X hor good).sample n l)) hp0 (mass_mono X _ n _ _) fun ω hω => ?_).trans
    ((event_power X.law _ (mass_meas X hs _ n univ) n0 zero_le_one (by positivity)
      (u := -(4*δ)) ((measure_toMeasurable _).trans_le (by rwa [one_mul])) hM).trans_eq ?_))
  · simp only [lateBad,mem_ofPred_eq,not_or,not_not] at hω
    exact mass_zero X (measurableSet_le measurable_const measurable_fst)
      (hω.2.mono fun o ho ha => (ho ha).le)
  · congr 1
    rw [one_mul,← Real.rpow_mul hM0.le,Real.mul_rpow hM0.le (by positivity),
      ← Real.rpow_mul n0.le]
    congr 2
    · ring
    · field_simp
      ring

/-- **L:mix-cut-late** from D2, D8 and L:mix-cut-mass. -/
theorem lateCutSupply.{v} : LateCutSupply.{v} := by
  intro hs hW hC hM ζ hζ
  obtain ⟨δ,hδ,hE⟩ := late_ev hs hW hC hζ
  refine ⟨δ,hδ,fun a b R t₀ hr C₀ hC₀ => ⟨fun c₀ _ => lists_of_ev ?_,
    fun p hp => late_weight hδ hζ hM hr hC₀ (hE a b R t₀ hr C₀ hC₀) hp⟩⟩
  filter_upwards [hE a b R t₀ hr C₀ hC₀ c₀,eventually_ge_atTop 1] with n hE hn
  intro S _ X hor good hG h1 h2 A hA g hg l hl hprem
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hh : 0 ≤ hor n := (pos_of_mul_pos_right (by linarith) X.pos.le).le
  have hE := hE S X hor good hG h1 h2 A hA g hg l hl hprem
  have hs := regular X hG hh l
  rw [meeting_mean X hG hh fun k => (hl.2 k).1]
  refine ⟨ENNReal.toReal_le_of_le_ofReal (by positivity) hE,?_,prob_le_one⟩
  have hc : X.law ((stickyFamily X hor good).sample n l).meetsᶜ ≤
      ENNReal.ofReal ((n : ℝ) ^ (-(4 * δ))) := (measure_mono fun ω hω => Or.inl hω).trans hE
  calc (1 : ℝ≥0∞) = X.law ((stickyFamily X hor good).sample n l).meets +
        X.law ((stickyFamily X hor good).sample n l).meetsᶜ := by
        rw [measure_add_measure_compl hs.meets,measure_univ]
    _ ≤ _ := by gcongr

end TetrominoDeposition.Mix.NearCuts
