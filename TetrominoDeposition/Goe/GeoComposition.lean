/-
Le Chen. T:goe-flat by the short route: the steps of a limit compose in law, over
two independent copies.
-/
module

public import TetrominoDeposition.Goe.GeoPair
public import TetrominoDeposition.Goe.GeoLaw
public import Mathlib.Data.Rat.Denumerable

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Goe
namespace Geo

/-! ### Labels at a middle level -/

lemma dyadic_sum {a b : ℝ} (ha : IsDyadic a) (hb : IsDyadic b) : IsDyadic (a + b) := by
  obtain ⟨A, i, rfl⟩ := ha
  obtain ⟨B, j, rfl⟩ := hb
  refine ⟨A * 2 ^ j + B * 2 ^ i, i + j, ?_⟩
  push_cast
  rw [pow_add]
  field_simp

/-- At a dyadic duration a third of the levels is an integer at all large scales. -/
lemma third_exact {h : ℝ} (dy : IsDyadic h) : ∀ᶠ m in atTop, ∃ t : ℤ, (levels h m : ℤ) = 3 * t := by
  have ex := levels_exact dy
  obtain ⟨M, j, rfl⟩ := dy
  filter_upwards [eventually_ge_atTop j, ex] with m hm he
  refine ⟨(M * 2 ^ (m - j) : ℕ), ?_⟩
  have : (2 : ℝ) ^ m = 2 ^ (m - j) * 2 ^ j := by rw [← pow_add, Nat.sub_add_cancel hm]
  have e : ((levels ((M : ℝ) / 2 ^ j) m : ℤ) : ℝ) = ((3 * (M * 2 ^ (m - j) : ℕ) : ℤ) : ℝ) := by
    push_cast
    rw [he]
    unfold scale
    push_cast
    rw [this]
    field_simp
  exact_mod_cast e

/-- The arithmetic of the two halves at one scale. -/
structure Halves (a b : ℝ) (m : ℕ) (t : ℤ) : Prop where
  third : (levels a m : ℤ) = 3 * t
  sum : levels (a + b) m = levels a m + levels b m

lemma halves_eventually {a b : ℝ} (ha : IsDyadic a) (hb : IsDyadic b) :
    ∀ᶠ m in atTop, ∃ t, Halves a b m t := by
  filter_upwards [third_exact ha, levels_exact ha, levels_exact hb, levels_exact (dyadic_sum ha hb)]
    with m ⟨t, ht⟩ h₁ h₂ h₃
  refine ⟨t, ht, ?_⟩
  have : (levels (a + b) m : ℝ) = levels a m + levels b m := by rw [h₁, h₂, h₃]; ring
  exact_mod_cast this

namespace Halves

variable {a b : ℝ} {m : ℕ} {t : ℤ}

lemma end_left (H : Halves a b m t) (z : ℝ) : endAt a z m = startAt z m + t := by
  have e : (levels a m : ℝ) / 3 = (t : ℝ) := by
    have : ((levels a m : ℤ) : ℝ) = ((3 * t : ℤ) : ℝ) := by rw [H.third]
    push_cast at this
    linarith
  rw [endAt, e, Int.floor_add_intCast, startAt]

lemma end_right (H : Halves a b m t) (y : ℝ) : endAt (a + b) y m - t = endAt b y m := by
  have : ((levels a m : ℤ) : ℝ) = ((3 * t : ℤ) : ℝ) := by rw [H.third]
  push_cast at this
  have e : y * unit m + (levels (a + b) m : ℕ) / 3 = y * unit m + levels b m / 3 + (t : ℝ) := by
    rw [H.sum]; push_cast; linarith
  rw [endAt, e, Int.floor_add_intCast, add_sub_cancel_right, endAt]

lemma site_left (H : Halves a b m t) (n : ℕ) (r : ℤ) :
    site n (levels a m) (r + t) = site n 0 r := by
  rw [H.third]; unfold site; push_cast; congr 1; ring

end Halves

/-- The strips keep the middle point of a maximal path in a bounded set. -/
lemma middle_bound {c₁ C₁ c₂ u a b ρ R x y z A B : ℝ} (hc₁ : 0 < c₁) (hC₁ : 0 < C₁) (hc₂ : 0 < c₂)
    (hu : 1 ≤ u) (ha : 0 < a) (hb : 0 < b) (hab : a + b ≤ 1) (hx : |x| ≤ ρ) (hy : |y| ≤ ρ)
    (hR : ρ + 1 + (3 * c₂ * u + C₁ * ((2 * ρ) ^ 2 / (a + b))) / c₁ ≤ R)
    (k₁ : A ≤ -(c₁ * ((z - x) ^ 2 / a)) + c₂ * a ^ (1 / 3 : ℝ) * u)
    (k₂ : B ≤ -(c₁ * ((y - z) ^ 2 / b)) + c₂ * b ^ (1 / 3 : ℝ) * u)
    (k₃ : -(C₁ * ((y - x) ^ 2 / (a + b))) - c₂ * (a + b) ^ (1 / 3 : ℝ) * u ≤ A + B) :
    z ∈ Icc (-R) R := by
  have root {h : ℝ} (h₀ : 0 < h) (h₁ : h ≤ 1) :
      c₂ * h ^ (1 / 3 : ℝ) * u ≤ c₂ * u := by
    have := Real.rpow_le_one h₀.le h₁ (by norm_num : (0 : ℝ) ≤ 1 / 3)
    calc c₂ * h ^ (1 / 3 : ℝ) * u ≤ c₂ * 1 * u := by gcongr
      _ = c₂ * u := by ring
  have r₁ := root ha (by linarith)
  have r₂ := root hb (by linarith)
  have r₃ := root (add_pos ha hb) hab
  set K : ℝ := 3 * c₂ * u + C₁ * ((2 * ρ) ^ 2 / (a + b)) with hK
  have K₀ : 0 < K := by positivity
  have d₁ : C₁ * ((y - x) ^ 2 / (a + b)) ≤ C₁ * ((2 * ρ) ^ 2 / (a + b)) := by
    have : (y - x) ^ 2 ≤ (2 * ρ) ^ 2 := sq_le_sq' (by linarith [abs_le.1 hx, abs_le.1 hy])
      (by linarith [abs_le.1 hx, abs_le.1 hy])
    gcongr
  have d₂ : 0 ≤ c₁ * ((y - z) ^ 2 / b) := by positivity
  have d₃ : c₁ * (z - x) ^ 2 ≤ c₁ * ((z - x) ^ 2 / a) := by
    gcongr
    exact le_div_self (sq_nonneg _) ha (by linarith)
  have main : c₁ * (z - x) ^ 2 ≤ K := by linarith
  refine abs_le.1 (not_lt.1 fun hn => ?_)
  have far : 1 + K / c₁ ≤ |z - x| := by
    have := abs_sub_abs_le_abs_sub z x
    linarith
  have sq : (1 + K / c₁) ^ 2 ≤ (z - x) ^ 2 := by
    rw [← sq_abs (z - x)]
    exact pow_le_pow_left₀ (by positivity) far 2
  have e : c₁ * (1 + K / c₁) ^ 2 = c₁ + 2 * K + K ^ 2 / c₁ := by field_simp; ring
  have : 0 < K ^ 2 / c₁ := by positivity
  linarith [mul_le_mul_of_nonneg_left sq hc₁.le]

/-! ### The composed step -/

variable {T Ω : Type} [MeasurableSpace T] [MeasurableSpace Ω] {μ : Measure T}
  [IsProbabilityMeasure μ] {w : T → Weights} {φ : ℕ → ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {k : ℝ → Ω → ℝ → ℝ → ℝ}

/-- The composition of two independent steps. -/
def composed (k : ℝ → Ω → ℝ → ℝ → ℝ) (a b : ℝ) (q : Ω × Ω) (x y : ℝ) : ℝ :=
  ⨆ z : ℝ, k a q.1 x z + k b q.2 z y

omit [IsProbabilityMeasure P] in
lemma ident_law {E : Type} [MeasurableSpace E] {ν : Measure T} {U : T → E} {S : Type}
    [MeasurableSpace S] {ν' : Measure S} {U' : S → E} (hU : Measurable U) (hU' : Measurable U')
    (h : ν.map U = ν'.map U') {A : Set E} (hA : MeasurableSet A) :
    ν {τ | U τ ∈ A} = ν' {τ | U' τ ∈ A} := by
  have := congrArg (fun m : Measure E => m A) h
  simp only [Measure.map_apply hU hA, Measure.map_apply hU' hA] at this
  exact this

lemma GeoLimit.value (H : GeoLimit μ w φ P k) {h : ℝ} (h₀ : 0 < h) (x y : ℝ) :
    Measurable fun ω => k h ω x y :=
  (measurable_pi_apply y).comp ((measurable_pi_apply x).comp (H.measurable h h₀))

lemma GeoLimit.along (H : GeoLimit μ w φ P k) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (q : Ω × Ω)
    (x y : ℝ) : Continuous fun z => k a q.1 x z + k b q.2 z y :=
  ((H.continuous a ha q.1).comp (continuous_const.prodMk continuous_id)).add
    ((H.continuous b hb q.2).comp (continuous_id.prodMk continuous_const))

lemma GeoLimit.composed_value (H : GeoLimit μ w φ P k) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (x y : ℝ) : Measurable fun q : Ω × Ω => composed k a b q x y := by
  have e : (fun q : Ω × Ω => composed k a b q x y) =
      fun q => ⨆ r : ℚ, k a q.1 x r + k b q.2 r y :=
    funext fun q => sup_rational (H.along ha hb q x y)
  rw [e]
  exact Measurable.iSup fun r => ((H.value ha _ _).comp measurable_fst).add
    ((H.value hb _ _).comp measurable_snd)

/-- The scaled passages at the labels next to finitely many pairs of points. -/
def reads (h : ℝ) (m : ℕ) {ι : Type} (x y : ι → ℝ) (w : Weights) (s : ι) : ℝ :=
  scaled (scale m) w (levels h m) (startAt (x s) m) (endAt h (y s) m)

lemma reads_measurable (h : ℝ) (m : ℕ) {ι : Type} (x y : ι → ℝ) : Measurable (reads h m x y) :=
  Measurable.of_eval fun _ => scaled_measurable _ _ _ _

lemma GeoLimit.reads_limit (H : GeoLimit μ w φ P k) (hw : FairWeights μ w) {h : ℝ}
    (dy : IsDyadic h) (h₀ : 0 < h) (h₁ : h ≤ 1) {ι : Type} [Fintype ι] (x y : ι → ℝ) :
    TendstoInDistribution (fun m τ => reads h (φ m) x y (w τ)) atTop
      (fun ω s => k h ω (x s) (y s)) (fun _ => μ) P :=
  H.sites hw dy h₀ h₁ (fun s => startAt_tendsto H.mono (x s))
    (fun s => endAt_tendsto H.mono h (y s))

/-- The passages of the stacked weights have the law of the passages of the model. -/
lemma FairWeights.stack_law (hw : FairWeights μ w) (t : ℤ) (L : ℕ) {A : Set Weights}
    (hA : MeasurableSet A) :
    μ {τ | w τ ∈ A} = (μ.prod μ) {p | stack t L (w p.1) (w p.2) ∈ A} :=
  ident_law hw.measurable (hw.stacked t L).measurable
    (hw.map_eq.trans (hw.stacked t L).map_eq.symm) hA

/-! ### The composed step is at least as likely to be small -/

lemma GeoLimit.below_finite (hC : PassageComposition) (H : GeoLimit μ w φ P k)
    (hw : FairWeights μ w) {a b : ℝ} (da : IsDyadic a) (db : IsDyadic b) (ha : 0 < a) (hb : 0 < b)
    (hab : a + b ≤ 1) {ι : Type} [Fintype ι] (x y c : ι → ℝ) (Z : Finset ℚ) {ε : ℝ} (hε : 0 < ε) :
    P {ω | ∀ s, k (a + b) ω (x s) (y s) ≤ c s} ≤
      (P.prod P) {q | ∀ s, ∀ z ∈ Z, k a q.1 (x s) z + k b q.2 z (y s) ≤ c s + ε} := by
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  let x₁ : ι × Z → ℝ := fun e => x e.1
  let z₁ : ι × Z → ℝ := fun e => ((e.2 : ℚ) : ℝ)
  let y₁ : ι × Z → ℝ := fun e => y e.1
  have lim := pair_limit (H.reads_limit hw da ha (by linarith) x₁ z₁)
    (H.reads_limit hw db hb (by linarith) z₁ y₁)
  let F : Set ((ι × Z → ℝ) × (ι × Z → ℝ)) := {v | ∀ e, v.1 e + v.2 e ≤ c e.1 + ε}
  have cF : IsClosed F := by
    have : F = ⋂ e, {v | v.1 e + v.2 e ≤ c e.1 + ε} := by ext; simp [F]
    rw [this]
    exact isClosed_iInter fun e => isClosed_le (by fun_prop) continuous_const
  let G : Set (ι → ℝ) := {v | ∀ s, v s < c s + ε}
  have oG : IsOpen G := by
    have : G = ⋂ s, {v | v s < c s + ε} := by ext; simp [G]
    rw [this]
    exact isOpen_iInter_of_finite fun s => isOpen_lt (by fun_prop) continuous_const
  have eF : {q : Ω × Ω | ∀ s, ∀ z ∈ Z, k a q.1 (x s) z + k b q.2 z (y s) ≤ c s + ε} =
      {q | ((fun e => k a q.1 (x₁ e) (z₁ e)), fun e => k b q.2 (z₁ e) (y₁ e)) ∈ F} := by
    ext q
    exact ⟨fun h e => h e.1 e.2 e.2.2, fun h s z hz => h (s, ⟨z, hz⟩)⟩
  rw [eF]
  refine (measure_mono (t := {ω | (fun s => k (a + b) ω (x s) (y s)) ∈ G}) fun ω h s =>
    (h s).trans_lt (by linarith)).trans ?_
  refine open_bound (H.reads_limit hw (dyadic_sum da db) (add_pos ha hb) hab x y) oG ?_
  have re : ∀ᶠ m in atTop, ∀ e : ι × Z,
      Reach (startAt (x₁ e) (φ m)) (levels a (φ m)) (endAt a (z₁ e) (φ m)) ∧
      Reach (startAt (z₁ e) (φ m)) (levels b (φ m)) (endAt b (y₁ e) (φ m)) :=
    eventually_all.2 fun e => (reach_eventually H.mono ha (by linarith) _ _).and
      (reach_eventually H.mono hb (by linarith) _ _)
  have re' : ∀ᶠ m in atTop, ∀ s,
      Reach (startAt (x s) (φ m)) (levels (a + b) (φ m)) (endAt (a + b) (y s) (φ m)) :=
    eventually_all.2 fun s => reach_eventually H.mono (add_pos ha hb) hab _ _
  filter_upwards [closed_bound lim cF (ENNReal.coe_pos.2 hδ), re, re',
    H.mono.tendsto_atTop.eventually (halves_eventually da db)] with m h₁ h₂ h₃ ⟨t, ht⟩
  refine le_trans ?_ h₁
  rw [show {τ | reads (a + b) (φ m) x y (w τ) ∈ G} =
    {τ | w τ ∈ reads (a + b) (φ m) x y ⁻¹' G} from rfl,
    hw.stack_law t (levels a (φ m)) (reads_measurable _ _ _ _ oG.measurableSet)]
  refine measure_mono fun p hp e => ?_
  have q₁ := (h₂ e).1
  have q₂ := (h₂ e).2
  have hp' := hp e.1
  have q₃ := h₃ e.1
  change scaled _ (stack t _ _ _) _ _ _ < _ at hp'
  rw [ht.sum] at hp' q₃
  rw [ht.end_left] at q₁
  rw [← ht.end_right (y₁ e)] at q₂
  have := (stack_scaled hC (n := scale (φ m)) (w p.1) (w p.2) q₃).1 _ q₁ q₂
  change scaled _ _ _ _ (endAt a (z₁ e) (φ m)) + scaled _ _ _ _ (endAt b (y₁ e) (φ m)) ≤ _
  rw [ht.end_left, ← ht.end_right (y₁ e)]
  exact (this.trans_lt hp').le

lemma GeoLimit.below (hC : PassageComposition) (H : GeoLimit μ w φ P k)
    (hw : FairWeights μ w) {a b : ℝ} (da : IsDyadic a) (db : IsDyadic b) (ha : 0 < a) (hb : 0 < b)
    (hab : a + b ≤ 1) {ι : Type} [Fintype ι] (x y c : ι → ℝ) :
    P {ω | ∀ s, k (a + b) ω (x s) (y s) ≤ c s} ≤
      (P.prod P) {q | ∀ s, composed k a b q (x s) (y s) ≤ c s} := by
  classical
  refine right_limit (X := fun q s => composed k a b q (x s) (y s))
    (Measurable.of_eval fun s => H.composed_value ha hb _ _) fun ε hε => ?_
  let Z (n : ℕ) : Finset ℚ := (Finset.range n).image (Denumerable.ofNat ℚ)
  let D (n : ℕ) : Set (Ω × Ω) :=
    {q | ∀ s, ∀ z ∈ Z n, k a q.1 (x s) z + k b q.2 z (y s) ≤ c s + ε}
  have mD (n : ℕ) : MeasurableSet (D n) := by
    have : D n = ⋂ s, ⋂ z ∈ Z n, {q | k a q.1 (x s) z + k b q.2 z (y s) ≤ c s + ε} := by
      ext; simp [D]
    rw [this]
    exact MeasurableSet.iInter fun s => Finset.measurableSet_biInter _ fun z _ =>
      measurableSet_le (((H.value ha _ _).comp measurable_fst).add
        ((H.value hb _ _).comp measurable_snd)) measurable_const
  have an : Antitone D := fun m n h q hq s z hz =>
    hq s z (Finset.image_subset_image (Finset.range_mono h) hz)
  refine le_trans ?_ (measure_mono (s := ⋂ n, D n) fun q hq s => ?_)
  · rw [an.measure_iInter (fun n => (mD n).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
    exact le_iInf fun n => H.below_finite hC hw da db ha hb hab x y c (Z n) hε
  · rw [composed, sup_rational (H.along ha hb q _ _)]
    refine ciSup_le fun r =>
      mem_iInter.1 hq (@Encodable.encode ℚ Denumerable.toEncodable r + 1) s r ?_
    exact Finset.mem_image.2 ⟨@Encodable.encode ℚ Denumerable.toEncodable r, by simp,
      Denumerable.ofNat_encode r⟩

/-! ### The composed step is at most as likely to be small -/

omit [IsProbabilityMeasure P] in
lemma strip_bounded {k' : ℝ → Ω → ℝ → ℝ → ℝ} (hk : QuadraticStrip P k') {h : ℝ} (h₀ : 0 < h)
    (y : ℝ) : ∀ᵐ ω ∂P, ∃ B, ∀ x, k' h ω x y ≤ B := by
  obtain ⟨c, C, n, c₀, C₀, hk⟩ := hk
  rw [ae_iff]
  refine le_antisymm (le_of_forall_pos_le_add fun δ hδ => ?_) zero_le
  have lim : Tendsto (fun u : ℝ => ENNReal.ofReal (C * Real.exp (-u))) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal ((Real.tendsto_exp_neg_atTop_nhds_zero).const_mul C)
    rwa [mul_zero, ENNReal.ofReal_zero] at this
  obtain ⟨u, h₁, h₂⟩ := ((lim.eventually_lt_const hδ).and (eventually_ge_atTop 1)).exists
  rw [zero_add]
  refine le_trans (measure_mono ?_) ((hk h y u h₀ h₂).trans h₁.le)
  intro ω hω hn
  refine hω ⟨C * h ^ (1 / 3 : ℝ) * u ^ n, fun x => ?_⟩
  have := (hn y ⟨le_rfl, le_add_of_nonneg_right (by positivity)⟩ x).2
  have : 0 ≤ c * ((y - x) ^ 2 / h) := by positivity
  linarith

/-- The maximum over a bounded set of middle points. -/
def window {R : ℝ} (hR : 1 ≤ R) (p : C(Square R, ℝ) × C(Square R, ℝ)) (x y : ℝ) : ℝ :=
  sSup ((fun z : Icc (-R) R => p.1 (clamp hR x, z) + p.2 (z, clamp hR y)) '' univ)

lemma window_continuous {R : ℝ} (hR : 1 ≤ R) :
    Continuous fun e : (C(Square R, ℝ) × C(Square R, ℝ)) × ℝ × ℝ => window hR e.1 e.2.1 e.2.2 := by
  refine isCompact_univ.continuous_sSup (f := fun (e : (C(Square R, ℝ) × C(Square R, ℝ)) × ℝ × ℝ)
    (z : Icc (-R) R) => e.1.1 (clamp hR e.2.1, z) + e.1.2 (z, clamp hR e.2.2)) ?_
  have c₁ : Continuous fun e : ((C(Square R, ℝ) × C(Square R, ℝ)) × ℝ × ℝ) × Icc (-R) R =>
      clamp hR e.1.2.1 := continuous_projIcc.comp (by fun_prop)
  have c₂ : Continuous fun e : ((C(Square R, ℝ) × C(Square R, ℝ)) × ℝ × ℝ) × Icc (-R) R =>
      clamp hR e.1.2.2 := continuous_projIcc.comp (by fun_prop)
  exact (continuous_eval.comp ((by fun_prop : Continuous fun
      e : ((C(Square R, ℝ) × C(Square R, ℝ)) × ℝ × ℝ) × Icc (-R) R => e.1.1.1).prodMk
        (c₁.prodMk continuous_snd))).add
    (continuous_eval.comp ((by fun_prop : Continuous fun
      e : ((C(Square R, ℝ) × C(Square R, ℝ)) × ℝ × ℝ) × Icc (-R) R => e.1.1.2).prodMk
        (continuous_snd.prodMk c₂)))

lemma le_window {R : ℝ} (hR : 1 ≤ R) (p : C(Square R, ℝ) × C(Square R, ℝ)) {x y z : ℝ}
    (hx : x ∈ Icc (-R) R) (hy : y ∈ Icc (-R) R) (hz : z ∈ Icc (-R) R) :
    p.1 (⟨x, hx⟩, ⟨z, hz⟩) + p.2 (⟨z, hz⟩, ⟨y, hy⟩) ≤ window hR p x y := by
  have ex : clamp hR x = ⟨x, hx⟩ := projIcc_of_mem _ _
  have ey : clamp hR y = ⟨y, hy⟩ := projIcc_of_mem _ _
  unfold window
  rw [ex, ey]
  exact le_csSup (isCompact_univ.image (by fun_prop)).bddAbove ⟨⟨z, hz⟩, mem_univ _, rfl⟩

/-- The strips at the three passages of one pair of points. -/
def Strips (c C u a b : ℝ) (m : ℕ) (t : ℤ) (x y : ℝ) (v v' : Weights) : Prop :=
  (∀ j, Reach (startAt x m) (levels a m) j → InStrip c C u v (startAt x m) 0 (levels a m) j) ∧
  (∀ i, Reach i (levels b m) (endAt b y m) → InStrip c C u v' i 0 (levels b m) (endAt b y m)) ∧
  (∀ j, Reach (startAt x m) (levels (a + b) m) j →
    InStrip c C u (stack t (levels a m) v v') (startAt x m) 0 (levels (a + b) m) j)

lemma strips_likely {c C : ℝ}
    (hS : ∀ (T : Type) [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ]
      (w : T → Weights), FairWeights μ w → ∀ (l e : ℤ) (L : ℕ) (u : ℝ), 1 ≤ L → 1 ≤ u →
        μ {τ | ¬ ∀ i j : ℤ, Reach i L j → (j : ℝ) ∈ Icc (e : ℝ) (e + (L : ℝ) ^ (2 / 3 : ℝ)) →
          InStrip c C u (w τ) i l L j} ≤ ENNReal.ofReal (C * Real.exp (-u)) ∧
        μ {τ | ¬ ∀ i j : ℤ, Reach i L j → (i : ℝ) ∈ Icc (e : ℝ) (e + (L : ℝ) ^ (2 / 3 : ℝ)) →
          InStrip c C u (w τ) i l L j} ≤ ENNReal.ofReal (C * Real.exp (-u)))
    (hw : FairWeights μ w) {a b u : ℝ} (hu : 1 ≤ u) {m : ℕ} (t : ℤ) (ha : 1 ≤ levels a m)
    (hb : 1 ≤ levels b m) (hab : 1 ≤ levels (a + b) m) (x y : ℝ) :
    (μ.prod μ) {p | ¬ Strips c C u a b m t x y (w p.1) (w p.2)} ≤
      3 * ENNReal.ofReal (C * Real.exp (-u)) := by
  have self (e : ℤ) (L : ℕ) : (e : ℝ) ∈ Icc (e : ℝ) (e + (L : ℝ) ^ (2 / 3 : ℝ)) :=
    ⟨le_rfl, le_add_of_nonneg_right (by positivity)⟩
  have b₁ := (hS T μ w hw 0 (startAt x m) (levels a m) u ha hu).2
  have b₂ := (hS T μ w hw 0 (endAt b y m) (levels b m) u hb hu).1
  have b₃ := (hS _ _ _ (hw.stacked t (levels a m)) 0 (startAt x m) (levels (a + b) m) u hab hu).2
  set A₁ := {τ | ¬ ∀ i j : ℤ, Reach i (levels a m) j → (i : ℝ) ∈ Icc (startAt x m : ℝ)
    (startAt x m + (levels a m : ℝ) ^ (2 / 3 : ℝ)) → InStrip c C u (w τ) i 0 (levels a m) j}
  set A₂ := {τ | ¬ ∀ i j : ℤ, Reach i (levels b m) j → (j : ℝ) ∈ Icc (endAt b y m : ℝ)
    (endAt b y m + (levels b m : ℝ) ^ (2 / 3 : ℝ)) → InStrip c C u (w τ) i 0 (levels b m) j}
  set A₃ := {p : T × T | ¬ ∀ i j : ℤ, Reach i (levels (a + b) m) j → (i : ℝ) ∈
    Icc (startAt x m : ℝ) (startAt x m + (levels (a + b) m : ℝ) ^ (2 / 3 : ℝ)) →
      InStrip c C u (stack t (levels a m) (w p.1) (w p.2)) i 0 (levels (a + b) m) j}
  have sub : {p : T × T | ¬ Strips c C u a b m t x y (w p.1) (w p.2)} ⊆
      A₁ ×ˢ univ ∪ univ ×ˢ A₂ ∪ A₃ := by
    intro p hp
    by_contra hn
    simp only [mem_union, mem_prod, mem_univ, and_true, true_and, not_or] at hn
    obtain ⟨⟨n₁, n₂⟩, n₃⟩ := hn
    exact hp ⟨fun j r => not_not.1 n₁ _ j r (self _ _), fun i r => not_not.1 n₂ i _ r (self _ _),
      fun j r => not_not.1 n₃ _ j r (self _ _)⟩
  refine (measure_mono sub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add (measure_union_le _ _) b₃).trans ?_
  rw [Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one, one_mul,
    show (3 : ℝ≥0∞) = 1 + 1 + 1 by norm_num, add_mul, add_mul, one_mul]
  exact add_le_add (add_le_add b₁ b₂) le_rfl

/-- On the good event the passage is below the window. -/
lemma below_window (hC : PassageComposition) {c C u a b ρ R e : ℝ} (c₀ : 0 < c) (C₀ : 0 < C)
    (hu : 1 ≤ u) (ha : 0 < a) (hb : 0 < b) (hab : a + b ≤ 1) (hR : 1 ≤ R) (ρR : ρ ≤ R)
    (hK : ρ + 1 + (3 * (C / sigma) * u + C * ell ^ 2 / sigma * ((2 * ρ) ^ 2 / (a + b))) /
      (c * ell ^ 2 / sigma) ≤ R) {m : ℕ} {t : ℤ} (ht : Halves a b m t)
    (ea : (levels a m : ℝ) = a * scale m) (eb : (levels b m : ℝ) = b * scale m)
    (es : (levels (a + b) m : ℝ) = (a + b) * scale m) {x y : ℝ} {v v' : Weights}
    (hs : Strips c C u a b m t x y v v') {I₁ I₂ : C(Square R, ℝ)} (n₁ : SliceNear a R e m v I₁)
    (n₂ : SliceNear b R e m v' I₂)
    (hr : Reach (startAt x m) (levels (a + b) m) (endAt (a + b) y m))
    (hx : |site (scale m) 0 (startAt x m)| ≤ ρ)
    (hy : |site (scale m) (levels b m) (endAt b y m)| ≤ ρ)
    (hy' : site (scale m) (levels (a + b) m) (endAt (a + b) y m) =
      site (scale m) (levels b m) (endAt b y m)) :
    scaled (scale m) (stack t (levels a m) v v') (levels (a + b) m) (startAt x m)
        (endAt (a + b) y m) ≤
      window hR (I₁, I₂) (site (scale m) 0 (startAt x m))
        (site (scale m) (levels b m) (endAt b y m)) + 2 * e := by
  have σ₀ := sigma_pos
  have l₀ := ell_pos
  have k₃ := (strip_units (add_pos ha hb) es (hs.2.2 _ hr)).1
  rw [hy'] at k₃
  have hr' := hr
  rw [ht.sum] at hr'
  obtain ⟨r, r₁, r₂, hq⟩ := (stack_scaled hC (n := scale m) v v' hr').2
  rw [ht.sum] at k₃ ⊢
  rw [hq] at k₃ ⊢
  rw [ht.end_right] at r₂ k₃ ⊢
  have k₁ := (strip_units ha ea (hs.1 _ r₁)).2
  have k₂ := (strip_units hb eb (hs.2.1 _ r₂)).2
  rw [ht.site_left] at k₁
  have hz := middle_bound (by positivity) (by positivity) (by positivity) hu ha hb hab hx hy hK
    k₁ k₂ k₃
  have hx' := abs_le.1 (hx.trans ρR)
  have hy'' := abs_le.1 (hy.trans ρR)
  have w₁ := (abs_le.1 (n₁ (startAt x m) (r + t) hx' (by rw [ht.site_left]; exact hz))).2
  have w₂ := (abs_le.1 (n₂ r (endAt b y m) hz hy'')).2
  have w₃ := le_window hR (I₁, I₂) hx' hy'' hz
  have ez : (⟨site (scale m) (levels a m) (r + t), by rw [ht.site_left]; exact hz⟩ : Icc (-R) R) =
      ⟨site (scale m) 0 r, hz⟩ := Subtype.ext (ht.site_left _ _)
  rw [ez] at w₁
  simp only at w₃
  linarith

/-- The window of the limit is below the composed step. -/
lemma window_below {R : ℝ} (hR : 1 ≤ R) {J₁ J₂ : C(Square R, ℝ)} {f g : ℝ → ℝ → ℝ}
    (h₁ : ∀ x y : Icc (-R) R, J₁ (x, y) = f x y) (h₂ : ∀ x y : Icc (-R) R, J₂ (x, y) = g x y)
    {x y : ℝ} (hx : x ∈ Icc (-R) R) (hy : y ∈ Icc (-R) R) (b₁ : ∃ B, ∀ z, f x z ≤ B)
    (b₂ : ∃ B, ∀ z, g z y ≤ B) : window hR (J₁, J₂) x y ≤ ⨆ z, f x z + g z y := by
  have ex : clamp hR x = ⟨x, hx⟩ := projIcc_of_mem _ _
  have ey : clamp hR y = ⟨y, hy⟩ := projIcc_of_mem _ _
  obtain ⟨B₁, b₁⟩ := b₁
  obtain ⟨B₂, b₂⟩ := b₂
  have bd : BddAbove (range fun z => f x z + g z y) :=
    ⟨B₁ + B₂, by rintro _ ⟨z, rfl⟩; exact add_le_add (b₁ z) (b₂ z)⟩
  unfold window
  rw [ex, ey]
  refine csSup_le ⟨_, ⟨x, hx⟩, mem_univ _, rfl⟩ ?_
  rintro _ ⟨z, -, rfl⟩
  simp only [h₁, h₂]
  exact le_ciSup bd (z : ℝ)

lemma GeoLimit.above (hC : PassageComposition) (hS : LatticeStrip) (H : GeoLimit μ w φ P k)
    (hw : FairWeights μ w) {a b : ℝ} (da : IsDyadic a) (db : IsDyadic b) (ha : 0 < a) (hb : 0 < b)
    (hab : a + b ≤ 1) {ι : Type} [Fintype ι] (x y c : ι → ℝ) :
    (P.prod P) {q | ∀ s, composed k a b q (x s) (y s) ≤ c s} ≤
      P {ω | ∀ s, k (a + b) ω (x s) (y s) ≤ c s} := by
  have ab₀ := add_pos ha hb
  refine right_limit (X := fun ω s => k (a + b) ω (x s) (y s))
    (Measurable.of_eval fun s => H.value ab₀ _ _) fun ε hε => ?_
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  obtain ⟨qs, qs'⟩ := limitStrip hS T Ω μ w φ P k hw H
  obtain ⟨c₀, C, hc₀, hC₀, hS⟩ := hS
  have σ₀ := sigma_pos
  have l₀ := ell_pos
  set η : ℝ := δ / 4 with hη
  have η₀ : 0 < η := by have : (0 : ℝ) < δ := hδ; positivity
  obtain ⟨u, u₁, u₂⟩ : ∃ u : ℝ, 1 ≤ u ∧ Fintype.card ι * (3 * (C * Real.exp (-u))) ≤ η := by
    have lim := ((Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C).const_mul 3).const_mul
      (Fintype.card ι : ℝ)
    rw [mul_zero, mul_zero, mul_zero] at lim
    obtain ⟨u, h₁, h₂⟩ := ((lim.eventually_lt_const η₀).and (eventually_ge_atTop 1)).exists
    exact ⟨u, h₂, h₁.le⟩
  set ρ : ℝ := 1 + ∑ s, (|x s| + |y s|) with hρ
  have ρ₁ : 1 ≤ ρ := le_add_of_nonneg_right (Finset.sum_nonneg fun s _ => by positivity)
  have inside (s : ι) : |x s| + |y s| < ρ := by
    have := Finset.single_le_sum (f := fun s => |x s| + |y s|) (fun s _ => by positivity)
      (Finset.mem_univ s)
    linarith
  have inx (s : ι) : |x s| < ρ := by linarith [inside s, abs_nonneg (y s)]
  have iny (s : ι) : |y s| < ρ := by linarith [inside s, abs_nonneg (x s)]
  set K : ℝ := (3 * (C / sigma) * u + C * ell ^ 2 / sigma * ((2 * ρ) ^ 2 / (a + b))) /
    (c₀ * ell ^ 2 / sigma) with hKdef
  have K₀ : 0 < K := by positivity
  set R : ℝ := ρ + 1 + K with hRdef
  have ρR : ρ ≤ R := by linarith
  have hR : 1 ≤ R := by linarith
  obtain ⟨I₁, J₁, j₁, l₁, n₁⟩ := H.slices a da ha (by linarith) R hR
  obtain ⟨I₂, J₂, j₂, l₂, n₂⟩ := H.slices b db hb (by linarith) R hR
  let g : (C(Square R, ℝ) × C(Square R, ℝ)) × (ι → ℝ × ℝ) → ι → ℝ :=
    fun e s => window hR e.1 (e.2 s).1 (e.2 s).2
  have hg : Continuous g := continuous_pi fun s =>
    (window_continuous hR).comp (continuous_fst.prodMk ((continuous_apply s).comp continuous_snd))
  let z : ι → ℝ × ℝ := fun s => (x s, y s)
  let zm : ℕ → ι → ℝ × ℝ := fun m s => (site (scale (φ m)) 0 (startAt (x s) (φ m)),
    site (scale (φ m)) (levels b (φ m)) (endAt b (y s) (φ m)))
  have tx (s : ι) := startAt_tendsto H.mono (x s)
  have ty (s : ι) := endAt_tendsto H.mono b (y s)
  have hz : Tendsto zm atTop (𝓝 z) := tendsto_pi_nhds.2 fun s => (tx s).prodMk_nhds (ty s)
  have hzm : TendstoInMeasure (μ.prod μ) (fun m (_ : T × T) => zm m) atTop fun _ => z :=
    tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const) (.of_forall fun _ => hz)
  have lim := (pair_limit l₁ l₂).continuous_comp_prodMk_of_tendstoInMeasure_const hg hzm
    fun _ => aemeasurable_const
  let G : Set (ι → ℝ) := {v | ∀ s, v s < c s + ε / 4}
  have oG : IsOpen G := by
    have : G = ⋂ s, {v | v s < c s + ε / 4} := by ext; simp [G]
    rw [this]
    exact isOpen_iInter_of_finite fun s => isOpen_lt (by fun_prop) continuous_const
  let F : Set (ι → ℝ) := {v | ∀ s, v s ≤ c s + ε}
  have cF : IsClosed F := by
    have : F = ⋂ s, {v | v s ≤ c s + ε} := by ext; simp [F]
    rw [this]
    exact isClosed_iInter fun s => isClosed_le (by fun_prop) continuous_const
  have start : (P.prod P) {q | ∀ s, composed k a b q (x s) (y s) ≤ c s} ≤
      (P.prod P) {q | g ((J₁ q.1, J₂ q.2), z) ∈ G} := by
    have bd₁ : ∀ᵐ q ∂P.prod P, ∀ s, ∃ B, ∀ z, k a q.1 (x s) z ≤ B :=
      ae_all_iff.2 fun s => Measure.quasiMeasurePreserving_fst.ae (strip_bounded qs' ha (x s))
    have bd₂ : ∀ᵐ q ∂P.prod P, ∀ s, ∃ B, ∀ z, k b q.2 z (y s) ≤ B :=
      ae_all_iff.2 fun s => Measure.quasiMeasurePreserving_snd.ae (strip_bounded qs hb (y s))
    refine measure_mono_ae ?_
    filter_upwards [bd₁, bd₂] with q h₁ h₂ hq s
    have := window_below hR (j₁ q.1) (j₂ q.2) (abs_le.1 ((inx s).le.trans ρR))
      (abs_le.1 ((iny s).le.trans ρR)) (h₁ s) (h₂ s)
    exact (this.trans (hq s)).trans_lt (by linarith)
  refine start.trans (open_bound lim oG ?_)
  have mη : (0 : ℝ≥0∞) < ENNReal.ofReal η := ENNReal.ofReal_pos.2 η₀
  have near : ∀ᶠ m in atTop, ∀ s, |site (scale (φ m)) 0 (startAt (x s) (φ m))| ≤ ρ ∧
      |site (scale (φ m)) (levels b (φ m)) (endAt b (y s) (φ m))| ≤ ρ :=
    eventually_all.2 fun s => ((tx s).abs.eventually_le_const (inx s)).and
      ((ty s).abs.eventually_le_const (iny s))
  have reach : ∀ᶠ m in atTop, ∀ s,
      Reach (startAt (x s) (φ m)) (levels (a + b) (φ m)) (endAt (a + b) (y s) (φ m)) :=
    eventually_all.2 fun s => reach_eventually H.mono ab₀ hab _ _
  have up {q : ℕ → Prop} (h : ∀ᶠ m in atTop, q m) : ∀ᶠ m in atTop, q (φ m) :=
    H.mono.tendsto_atTop.eventually h
  filter_upwards [closed_bound (H.reads_limit hw (dyadic_sum da db) ab₀ hab x y) cF mη,
    (n₁ (ε / 4) (by positivity)).eventually_le_const mη,
    (n₂ (ε / 4) (by positivity)).eventually_le_const mη, near, reach,
    up (halves_eventually da db), up (levels_exact da), up (levels_exact db),
    up (levels_exact (dyadic_sum da db)), up (level_bounds ha (by linarith)),
    up (level_bounds hb (by linarith)), up (level_bounds ab₀ hab)]
    with m f₁ f₂ f₃ f₄ f₅ ⟨t, ht⟩ ea eb es v₁ v₂ v₃
  rw [show {τ | reads (a + b) (φ m) x y (w τ) ∈ F} =
    {τ | w τ ∈ reads (a + b) (φ m) x y ⁻¹' F} from rfl,
    hw.stack_law t (levels a (φ m)) (reads_measurable _ _ _ _ cF.measurableSet)] at f₁
  set A₁ := {τ | ¬ SliceNear a R (ε / 4) (φ m) (w τ) (I₁ m τ)}
  set A₂ := {τ | ¬ SliceNear b R (ε / 4) (φ m) (w τ) (I₂ m τ)}
  let A₃ (s : ι) : Set (T × T) :=
    {p | ¬ Strips c₀ C u a b (φ m) t (x s) (y s) (w p.1) (w p.2)}
  have a₃ : (μ.prod μ) (⋃ s, A₃ s) ≤ ENNReal.ofReal η := by
    refine (measure_iUnion_le _).trans ?_
    rw [tsum_fintype]
    refine (Finset.sum_le_sum fun s _ =>
      strips_likely hS hw u₁ t v₁.1 v₂.1 v₃.1 (x s) (y s)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal u₂
  have sub : {p : T × T | g ((I₁ m p.1, I₂ m p.2), zm m) ∈ G} ⊆
      {p | stack t (levels a (φ m)) (w p.1) (w p.2) ∈ reads (a + b) (φ m) x y ⁻¹' F} ∪
        (A₁ ×ˢ univ ∪ univ ×ˢ A₂ ∪ ⋃ s, A₃ s) := by
    intro p hp
    by_contra hn
    simp only [mem_union, mem_prod, mem_univ, and_true, true_and, not_or, mem_iUnion,
      not_exists] at hn
    obtain ⟨n₀, ⟨n₁, n₂⟩, n₃⟩ := hn
    refine n₀ fun s => ?_
    have hy' : site (scale (φ m)) (levels (a + b) (φ m)) (endAt (a + b) (y s) (φ m)) =
        site (scale (φ m)) (levels b (φ m)) (endAt b (y s) (φ m)) := by
      rw [← ht.end_right, ht.sum]
      unfold site
      push_cast
      have : ((levels a (φ m) : ℤ) : ℝ) = ((3 * t : ℤ) : ℝ) := by rw [ht.third]
      push_cast at this
      rw [this]
      congr 1
      ring
    have key := below_window hC hc₀ hC₀ u₁ ha hb hab hR ρR hRdef.ge ht ea eb es
      (not_not.1 (n₃ s)) (not_not.1 n₁) (not_not.1 n₂) (f₅ s) (f₄ s).1 (f₄ s).2 hy'
    have := hp s
    change window hR (I₁ m p.1, I₂ m p.2) _ _ < _ at this
    change scaled _ _ _ _ _ ≤ _
    linarith
  refine (measure_mono sub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add f₁ ((measure_union_le _ _).trans
    (add_le_add (measure_union_le _ _) a₃))).trans ?_
  rw [Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one, one_mul]
  refine (add_le_add le_rfl (add_le_add (add_le_add f₂ f₃) le_rfl)).trans (le_of_eq ?_)
  have four : (δ : ℝ≥0∞) = ENNReal.ofReal η + (ENNReal.ofReal η + ENNReal.ofReal η +
      ENNReal.ofReal η) := by
    rw [← ENNReal.ofReal_add η₀.le η₀.le, ← ENNReal.ofReal_add (by positivity) η₀.le,
      ← ENNReal.ofReal_add η₀.le (by positivity), ← ENNReal.ofReal_coe_nnreal]
    congr 1
    rw [hη]
    ring
  rw [four]
  exact add_assoc _ _ _

/-- **T6b, composition.** Two independent steps of a limit compose to the step of the sum. -/
theorem limitComposition (hC : PassageComposition) (hS : LatticeStrip) : LimitComposition := by
  intro T Ω _ _ μ _ w φ P _ k hw H a b da db ha hb hab
  have ab₀ := add_pos ha hb
  have m₁ : Measurable (composed k a b) := Measurable.of_eval fun x => Measurable.of_eval fun y =>
    H.composed_value ha hb x y
  refine ident_of_vectors (X := composed k a b) m₁ (H.measurable _ ab₀) fun I => ?_
  have v₁ : Measurable fun q (e : I) => composed k a b q e.1.1 e.1.2 :=
    Measurable.of_eval fun e => H.composed_value ha hb _ _
  have v₂ : Measurable fun ω (e : I) => k (a + b) ω e.1.1 e.1.2 :=
    Measurable.of_eval fun e => H.value ab₀ _ _
  refine law_of_cdf fun c => ?_
  have mc : MeasurableSet {v : I → ℝ | ∀ e, v e ≤ c e} := by
    have : {v : I → ℝ | ∀ e, v e ≤ c e} = ⋂ e, {v | v e ≤ c e} := by ext; simp
    rw [this]
    exact MeasurableSet.iInter fun e => measurableSet_le (measurable_pi_apply e) measurable_const
  rw [Measure.map_apply v₁ mc, Measure.map_apply v₂ mc]
  exact le_antisymm
    (H.above hC hS hw da db ha hb hab (fun e : I => e.1.1) (fun e : I => e.1.2) c)
    (H.below hC hw da db ha hb hab (fun e : I => e.1.1) (fun e : I => e.1.2) c)

end Geo
end TetrominoDeposition.Goe
