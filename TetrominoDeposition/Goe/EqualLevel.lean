/-
Le Chen. T:goe-flat, unit U8, first part: profiles that are a two-sided Brownian motion plus a
random level. One step of an evolution keeps this form (stationarity), the maxima are finite
and the output is continuous almost surely, and the current at zero over a duration a has mean
absolute value at most C a^(1/3), with one constant for all such profiles. Book, Chapter 18.
The lemma `sSup_dense` and the idea of rational sites are taken from Goe/Jump/Output.lean
(`Jump.sSup_dense`, `Jump.ratOutput`), and `full_add` from Goe/Jump/Nested.lean there.
-/
module

public import TetrominoDeposition.Goe.EvolutionTarget
public import TetrominoDeposition.Goe.Line.Small
import Mathlib.Topology.Order.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal ENNReal

namespace TetrominoDeposition.Goe.Equal

/-! ### Rational sites -/

/-- The supremum of a set and of a dense part of it agree, bounded or not. -/
lemma sSup_dense {A C : Set ℝ} (h₁ : A ⊆ C) (h₂ : C ⊆ closure A) : sSup C = sSup A := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp only [closure_empty, subset_empty_iff] at h₂
    rw [h₂]
  by_cases b : BddAbove A
  · refine le_antisymm (csSup_le (hA.mono h₁) fun x hx => ?_)
      (csSup_le_csSup (b.closure.mono h₂) hA h₁)
    exact (isClosed_Iic (a := sSup A)).closure_subset_iff.2 (fun y hy => le_csSup b hy) (h₂ hx)
  · rw [Real.sSup_of_not_bddAbove b, Real.sSup_of_not_bddAbove fun h => b (h.mono h₁)]

/-- The output computed on the rational sites. -/
def out (k : ℝ → ℝ → ℝ) (H : ℝ → ℝ) (y : ℝ) : ℝ := ⨆ q : ℚ, H q + k q y

lemma section_cont {k : ℝ → ℝ → ℝ} (hk : Continuous (uncurry k)) (y : ℝ) :
    Continuous fun x => k x y :=
  hk.comp (by fun_prop : Continuous fun x : ℝ => (x, y))

lemma full_eq_out {k : ℝ → ℝ → ℝ} {H : ℝ → ℝ} (hk : Continuous (uncurry k)) (hH : Continuous H)
    (y : ℝ) : fullOutput k H y = out k H y := by
  refine sSup_dense ?_ ?_
  · rintro _ ⟨q, rfl⟩
    exact ⟨(q : ℝ), rfl⟩
  · have c : Continuous fun x => H x + k x y := hH.add (section_cont hk y)
    have d := c.range_subset_closure_image_dense (Rat.denseRange_cast (𝕜 := ℝ))
    rwa [← range_comp] at d

lemma out_meas {α : Type*} [MeasurableSpace α] {k : α → ℝ → ℝ → ℝ} {H : α → ℝ → ℝ}
    (hk : Measurable k) (hH : Measurable H) : Measurable fun p => out (k p) (H p) :=
  measurable_pi_iff.2 fun y => Measurable.iSup fun q =>
    ((measurable_pi_apply (q : ℝ)).comp hH).add
      ((measurable_pi_apply y).comp ((measurable_pi_apply (q : ℝ)).comp hk))

/-- A constant added to the input is added to the output, when the maximum is finite. -/
lemma full_add {k : ℝ → ℝ → ℝ} {H : ℝ → ℝ} {y : ℝ} (bd : BddAbove (range fun x => H x + k x y))
    (c : ℝ) : fullOutput k (fun x => H x + c) y = fullOutput k H y + c := by
  have m : (⨆ x, H x + k x y) + c = ⨆ x, (H x + k x y) + c :=
    (OrderIso.addRight c).map_ciSup bd
  rw [fullOutput, fullOutput, m]
  exact iSup_congr fun x => by ring

/-! ### Laws on a product -/

lemma map_pair {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {P : Measure Ω} {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure P]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : α → γ} {g : β → γ} (mf : Measurable f)
    (mg : Measurable g) (h : μ.map f = ν.map g) :
    (P.prod μ).map (fun p => (p.1, f p.2)) = (P.prod ν).map (fun p => (p.1, g p.2)) := by
  have a := Measure.map_prod_map P μ measurable_id mf
  have b := Measure.map_prod_map P ν measurable_id mg
  rw [h] at a
  exact a.symm.trans b

lemma ae_snd {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω}
    {μ : Measure X} [SFinite μ] {r : X → Prop} (h : ∀ᵐ x ∂μ, r x) :
    ∀ᵐ p ∂P.prod μ, r p.2 :=
  Measure.quasiMeasurePreserving_snd.ae h

/-! ### A path with the law of a motion -/

lemma motion_of_law {S X : Type} [MeasurableSpace S] [MeasurableSpace X] {Q : Measure S}
    {μ : Measure X} [IsProbabilityMeasure Q] [IsProbabilityMeasure μ] {B : S → ℝ → ℝ}
    {G : X → ℝ → ℝ} (hB : TwoSidedMotion Q B) (mG : Measurable G) (cG : ∀ x, Continuous (G x))
    (pG : ∀ x, G x 0 = 0) (h : μ.map G = Q.map B) : TwoSidedMotion μ G where
  measurable := mG
  continuous := cG
  pinned := pG
  independent n t ht := by
    have mg (i : Fin n) : Measurable fun H : ℝ → ℝ => H (t i.succ) - H (t i.castSucc) := by
      fun_prop
    have a : iIndepFun (fun (i : Fin n) s => B s (t i.succ) - B s (t i.castSucc)) Q :=
      hB.independent n t ht
    change iIndepFun (fun (i : Fin n) x => G x (t i.succ) - G x (t i.castSucc)) μ
    have a := (iIndepFun_iff_map_fun_eq_pi_map fun i =>
      ((mg i).comp hB.measurable).aemeasurable).1 a
    refine (iIndepFun_iff_map_fun_eq_pi_map fun i => ((mg i).comp mG).aemeasurable).2 ?_
    have e (i : Fin n) : μ.map (fun x => G x (t i.succ) - G x (t i.castSucc)) =
        Q.map fun s => B s (t i.succ) - B s (t i.castSucc) := by
      have := congrArg (Measure.map fun H : ℝ → ℝ => H (t i.succ) - H (t i.castSucc)) h
      rwa [Measure.map_map (mg i) mG, Measure.map_map (mg i) hB.measurable] at this
    have mm : Measurable fun (H : ℝ → ℝ) (i : Fin n) => H (t i.succ) - H (t i.castSucc) :=
      measurable_pi_iff.2 mg
    have f := congrArg (Measure.map fun (H : ℝ → ℝ) (i : Fin n) =>
      H (t i.succ) - H (t i.castSucc)) h
    rw [Measure.map_map mm mG, Measure.map_map mm hB.measurable] at f
    exact (f.trans a).trans (congrArg Measure.pi (funext fun i => (e i).symm))
  gaussian x y hxy := by
    have mg : Measurable fun H : ℝ → ℝ => H y - H x := by fun_prop
    have := congrArg (Measure.map fun H : ℝ → ℝ => H y - H x) h
    rw [Measure.map_map mg mG, Measure.map_map mg hB.measurable] at this
    exact ⟨(mg.comp mG).aemeasurable, this.trans (hB.gaussian x y hxy).map_eq⟩

/-! ### Profiles with a level -/

/-- The hypotheses of L:goe-gap for one family of steps and every Brownian input. -/
def Steps {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (k : ℝ → Ω → ℝ → ℝ → ℝ) : Prop :=
  ∀ (S : Type) [MeasurableSpace S] (Q : Measure S) [IsProbabilityMeasure Q] (B : S → ℝ → ℝ),
    TwoSidedMotion Q B → ShortEvolution P k Q B

/-- Almost surely R is a two-sided motion plus a random level. -/
def Level {X : Type} [MeasurableSpace X] (μ : Measure X) (R : X → ℝ → ℝ) : Prop :=
  ∃ (G : X → ℝ → ℝ) (c : X → ℝ), TwoSidedMotion μ G ∧ Measurable c ∧
    ∀ᵐ x ∂μ, ∀ y, R x y = G x y + c x

variable {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} {μ : Measure X}
  [IsProbabilityMeasure P] [IsProbabilityMeasure μ] {k : ℝ → Ω → ℝ → ℝ → ℝ} {R : X → ℝ → ℝ}

omit [IsProbabilityMeasure μ] in
lemma Level.of_motion (h : TwoSidedMotion μ R) : Level μ R :=
  ⟨R, 0, h, measurable_const, .of_forall fun x y => by simp⟩

omit [IsProbabilityMeasure μ] in
lemma Level.cont (h : Level μ R) : ∀ᵐ x ∂μ, Continuous (R x) := by
  obtain ⟨G, c, hG, -, e⟩ := h
  filter_upwards [e] with x hx
  rw [funext hx]
  exact (hG.continuous x).add continuous_const

omit [IsProbabilityMeasure P] in
/-- For a motion the output is measurable, at every sample equal to the rational output. -/
lemma motion_out_meas (hG : TwoSidedMotion μ R) (sh : Steps P k) {a : ℝ} (h0 : 0 < a)
    (h1 : a ≤ 1) : Measurable fun p : Ω × X => fullOutput (k a p.1) (R p.2) := by
  have ev := (sh X μ R hG).kernel
  have e : (fun p : Ω × X => fullOutput (k a p.1) (R p.2)) = fun p => out (k a p.1) (R p.2) :=
    funext fun p => funext fun y => full_eq_out (ev.continuous a h0 h1 p.1) (hG.continuous p.2) y
  rw [e]
  exact out_meas ((ev.measurable a h0 h1).comp measurable_fst) (hG.measurable.comp measurable_snd)

lemma restart (hG : TwoSidedMotion μ R) (sh : Steps P k) {a : ℝ} (h0 : 0 < a) (h1 : a ≤ 1) :
    Level (P.prod μ) fun p : Ω × X => fullOutput (k a p.1) (R p.2) := by
  classical
  have ev := sh X μ R hG
  have mF := motion_out_meas hG sh h0 h1
  set F : Ω × X → ℝ → ℝ := fun p => fullOutput (k a p.1) (R p.2) with hF
  have cF : ∀ᵐ p ∂P.prod μ, Continuous (F p) := by
    filter_upwards [ev.output a 0 h0 h1 (by simp)] with p hp
    simpa using hp.2
  let N := toMeasurable (P.prod μ) {p | ¬ Continuous (F p)}
  have mN : MeasurableSet N := measurableSet_toMeasurable _ _
  have nN : (P.prod μ) N = 0 := (measure_toMeasurable _).trans (ae_iff.1 cF)
  have out_N {p} (hp : p ∉ N) : Continuous (F p) := by
    by_contra h
    exact hp (subset_toMeasurable _ _ h)
  have mD : Measurable fun p y => F p y - F p 0 := measurable_pi_iff.2 fun y =>
    ((measurable_pi_apply y).comp mF).sub ((measurable_pi_apply 0).comp mF)
  let G : Ω × X → ℝ → ℝ := fun p => if p ∈ N then 0 else fun y => F p y - F p 0
  have mG : Measurable G := Measurable.ite mN measurable_const mD
  have eG : ∀ᵐ p ∂P.prod μ, G p = fun y => F p y - F p 0 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 nN] with p hp
    exact ite_eq_right hp
  refine ⟨G, fun p => F p 0, motion_of_law hG mG (fun p => ?_) (fun p => ?_) ?_,
    (measurable_pi_apply 0).comp mF, ?_⟩
  · by_cases hp : p ∈ N
    · simp only [G, ite_eq_left hp]
      exact continuous_const
    · simp only [G, ite_eq_right hp]
      exact (out_N hp).sub continuous_const
  · by_cases hp : p ∈ N <;> simp [G, hp]
  · rw [Measure.map_congr eG]
    exact (ev.stationary a h0 h1).map_eq
  · filter_upwards [eG] with p hp y
    rw [hp]
    ring

/-- One step keeps the form, and its maxima are finite. -/
theorem Level.step (h : Level μ R) (sh : Steps P k) {a : ℝ} (h0 : 0 < a) (h1 : a ≤ 1) :
    Level (P.prod μ) (fun p : Ω × X => fullOutput (k a p.1) (R p.2)) ∧
      ∀ᵐ p ∂P.prod μ, ∀ y, BddAbove (range fun x => R p.2 x + k a p.1 x y) := by
  obtain ⟨G, c, hG, mc, e⟩ := h
  obtain ⟨G', c', hG', mc', e'⟩ := restart hG sh h0 h1
  have bd : ∀ᵐ p ∂P.prod μ, ∀ y, BddAbove (range fun x => G p.2 x + k a p.1 x y) := by
    filter_upwards [(sh X μ G hG).output a 0 h0 h1 (by simp)] with p hp
    simpa using hp.1
  refine ⟨⟨G', fun p => c' p + c p.2, hG', mc'.add (mc.comp measurable_snd), ?_⟩, ?_⟩
  · filter_upwards [e', ae_snd e, bd] with p hp hq hb y
    rw [funext hq, full_add (hb y), hp y]
    ring
  · filter_upwards [ae_snd e, bd] with p hq hb y
    obtain ⟨M, hM⟩ := hb y
    refine ⟨M + c p.2, ?_⟩
    rintro _ ⟨x, rfl⟩
    have := hM ⟨x, rfl⟩
    simp only [hq x] at this ⊢
    linarith

/-- **The current at zero is small in mean**, with one constant for all profiles. -/
theorem current_small (sh : Steps P k) : ∃ C : ℝ, 0 < C ∧ ∀ (X : Type) [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (R : X → ℝ → ℝ), Level μ R →
    ∀ a : ℝ, 0 < a → a ≤ 1 →
      Integrable (fun p : Ω × X => fullOutput (k a p.1) (R p.2) 0 - R p.2 0) (P.prod μ) ∧
        ∫ p : Ω × X, |fullOutput (k a p.1) (R p.2) 0 - R p.2 0| ∂P.prod μ ≤
          C * a ^ (1 / 3 : ℝ) := by
  obtain ⟨S, _, Q, B, _, hB'⟩ := Line.lineExistence 2
  have hB : TwoSidedMotion Q B := twoSidedMotion_iff.2 hB'
  obtain ⟨C, hC, hm⟩ := (sh S Q B hB).moments
  refine ⟨C, hC, fun X _ μ _ R h a h0 h1 => ?_⟩
  obtain ⟨G, c, hG, -, e⟩ := h
  have ev := sh X μ G hG
  have mk := ev.kernel.measurable a h0 h1
  have ck := ev.kernel.continuous a h0 h1
  have bd : ∀ᵐ p ∂P.prod μ, ∀ y, BddAbove (range fun x => G p.2 x + k a p.1 x y) := by
    filter_upwards [ev.output a 0 h0 h1 (by simp)] with p hp
    simpa using hp.1
  let F : Ω × (ℝ → ℝ) → ℝ := fun q => out (k a q.1) q.2 0 - q.2 0
  have mF : Measurable F := ((measurable_pi_apply 0).comp (out_meas (mk.comp measurable_fst)
    measurable_snd)).sub ((measurable_pi_apply 0).comp measurable_snd)
  have ident : IdentDistrib (fun p : Ω × X => F (p.1, G p.2)) (fun p : Ω × S => F (p.1, B p.2))
      (P.prod μ) (P.prod Q) := by
    have m1 : Measurable fun p : Ω × X => (p.1, G p.2) :=
      measurable_fst.prodMk (hG.measurable.comp measurable_snd)
    have m2 : Measurable fun p : Ω × S => (p.1, B p.2) :=
      measurable_fst.prodMk (hB.measurable.comp measurable_snd)
    exact (IdentDistrib.mk m1.aemeasurable m2.aemeasurable (map_pair hG.measurable hB.measurable
      (Line.line_unique (twoSidedMotion_iff.1 hG) hB'))).comp mF
  have e1 : (fun p : Ω × X => fullOutput (k a p.1) (R p.2) 0 - R p.2 0) =ᵐ[P.prod μ]
      fun p => F (p.1, G p.2) := by
    filter_upwards [ae_snd e, bd] with p hq hb
    rw [funext hq, full_add (hb 0), full_eq_out (ck p.1) (hG.continuous p.2)]
    simp only [F]
    ring
  have b2 : eLpNorm (fun p : Ω × S => F (p.1, B p.2)) 2 (P.prod Q) ≤
      ENNReal.ofReal (C * a ^ (1 / 3 : ℝ)) := by
    have := (hm a 0 0 h0 h1 (by simp)).1
    simp only [zero_mul, add_zero] at this
    refine le_of_eq_of_le (congrArg (fun f => eLpNorm f 2 (P.prod Q)) (funext fun p => ?_)) this
    simp only [F]
    rw [full_eq_out (ck p.1) (hB.continuous p.2)]
  have b1 : eLpNorm (fun p : Ω × X => fullOutput (k a p.1) (R p.2) 0 - R p.2 0) 1 (P.prod μ) ≤
      ENNReal.ofReal (C * a ^ (1 / 3 : ℝ)) := by
    rw [eLpNorm_congr_ae e1]
    refine (eLpNorm_le_eLpNorm_of_exponent_le one_le_two).trans ?_
    rw [ident.eLpNorm_eq]
    exact b2
  have int : Integrable (fun p : Ω × X => fullOutput (k a p.1) (R p.2) 0 - R p.2 0)
      (P.prod μ) :=
    memLp_one_iff_integrable.1 ((memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2
      (b1.trans_lt ENNReal.ofReal_lt_top))
  refine ⟨int, ?_⟩
  have pos : 0 ≤ C * a ^ (1 / 3 : ℝ) := by positivity
  rw [← ENNReal.ofReal_le_ofReal_iff pos]
  refine le_of_eq_of_le ?_ b1
  rw [eLpNorm_one_eq_lintegral_eNorm int.1, ← ofReal_integral_norm_eq_lintegral_eNorm int]
  rfl

end TetrominoDeposition.Goe.Equal
