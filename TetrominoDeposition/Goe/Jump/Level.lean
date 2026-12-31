/-
Le Chen. The conclusion of L:goe-gap on the rational sites, and all laws of one short step
with one error of any order. Book, Chapter 18.
-/
module

public import TetrominoDeposition.Goe.Jump.Supply

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal

namespace TetrominoDeposition.Goe.Jump

section One

variable {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω} {Q : Measure S}
  {K : ℝ → Ω → ℝ → ℝ → ℝ} {B : S → ℝ → ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

lemma separated_meas (hB : TwoSidedMotion Q B) (ev : ShortEvolution P K Q B) {h : ℝ} (h0 : 0 < h)
    (h1 : h ≤ 1) (a z e : ℝ) : Measurable (separatedPair K B h a z e) := by
  have mB : Measurable fun p : Ω × S => B p.2 := hB.measurable.comp measurable_snd
  have mb (x : ℝ) : Measurable fun p : Ω × S => B p.2 x := (measurable_pi_apply x).comp mB
  have mH : Measurable fun p : Ω × S => (fun x => B p.2 x - B p.2 z : ℝ → ℝ) :=
    measurable_pi_iff.2 fun x => (mb x).sub (mb z)
  refine Measurable.prodMk (measurable_pi_iff.2 fun x => (mb x).sub (mb z))
    (measurable_pi_iff.2 fun y => ?_)
  have := rat_measurable ((ev.kernel.measurable h h0 h1).comp measurable_fst) mH univ (y : ℝ)
  have e : (fun p : Ω × S => fullOutput (K h p.1) (fun x => B p.2 x - B p.2 z) y) =
      fun p => ratOutput (K h p.1) univ (fun x => B p.2 x - B p.2 z) y := funext fun p =>
    full_eq_rat (ev.kernel.continuous h h0 h1 p.1) ((hB.continuous p.2).sub continuous_const) y
  change Measurable fun p : Ω × S => fullOutput (K h p.1) (fun x => B p.2 x - B p.2 z) y
  rw [e]
  exact this

/-- The separated pair, read on the rational sites and pinned at c. -/
def glue {a u b b' e : ℝ} {c : ℚ} (hc : (c : ℝ) ∈ Icc a u) (hb : b ≤ b')
    (x : (Icc a u → ℝ) × (Icc b e → ℝ)) : Path × Path := by
  classical
  exact (fun q => if h : (q : ℝ) ∈ Icc a u then x.1 ⟨q, h⟩ - x.1 ⟨c, hc⟩ else 0,
    fun q => if h : (q : ℝ) ∈ Icc b' e then x.2 ⟨q, hb.trans h.1, h.2⟩ - x.1 ⟨c, hc⟩ else 0)

lemma glue_meas {a u b b' e : ℝ} {c : ℚ} (hc : (c : ℝ) ∈ Icc a u) (hb : b ≤ b') :
    Measurable (glue (e := e) hc hb) := by
  classical
  have m1 (i : Icc a u) : Measurable fun x : (Icc a u → ℝ) × (Icc b e → ℝ) => x.1 i :=
    (measurable_pi_apply i).comp measurable_fst
  have m2 (i : Icc b e) : Measurable fun x : (Icc a u → ℝ) × (Icc b e → ℝ) => x.2 i :=
    (measurable_pi_apply i).comp measurable_snd
  refine Measurable.prodMk (measurable_pi_iff.2 fun q => ?_) (measurable_pi_iff.2 fun q => ?_)
  · by_cases h : (q : ℝ) ∈ Icc a u
    · simp only [h, dite_true]; exact (m1 _).sub (m1 _)
    · simp only [h, dite_false]; exact measurable_const
  · by_cases h : (q : ℝ) ∈ Icc b' e
    · simp only [h, dite_true]; exact (m2 _).sub (m1 _)
    · simp only [h, dite_false]; exact measurable_const

/-- The law of the pinned pair on the rational sites. -/
lemma glue_law (hB : TwoSidedMotion Q B) (ev : ShortEvolution P K Q B) {h : ℝ} (h0 : 0 < h)
    (h1 : h ≤ 1) {a u b' e : ℝ} {c : ℚ} (hc : (c : ℝ) ∈ Icc a u)
    (hb : u + h ^ (3 / 5 : ℝ) ≤ b') :
    ((kerAt P K h).prod (pathLaw Q B)).map (fun z => (clip (rats (Icc a u)) (pin c z.2),
        clip (rats (Icc b' e)) (act univ 0 z.1 (pin c z.2)))) =
      ((P.prod Q).map (separatedPair K B h a u e)).map (glue hc hb) := by
  classical
  have mK := ev.kernel.measurable h h0 h1
  have cK := ev.kernel.continuous h h0 h1
  have fin := finite_forward hB ev h0 h1
  rw [Finite, ← point_law mK hB.measurable, ae_map_iff (point_meas mK hB.measurable).aemeasurable
    finite_set] at fin
  rw [← point_law mK hB.measurable, Measure.map_map (by fun_prop) (point_meas mK hB.measurable),
    Measure.map_map (glue_meas hc hb) (separated_meas hB ev h0 h1 a u e)]
  refine Measure.map_congr ?_
  filter_upwards [fin] with p hp
  have full (q : ℚ) : fullOutput (K h p.1) (fun x => B p.2 x - B p.2 u) q =
      act univ 0 (kerQ (K h p.1)) (pathQ (B p.2)) q - B p.2 u := by
    have bd : BddAbove (range fun r : ℚ => (B p.2 r - B p.2 u) + K h p.1 r q) := by
      obtain ⟨d, hd⟩ := hp q
      refine ⟨d - B p.2 u, ?_⟩
      rintro _ ⟨r, rfl⟩
      have h : B p.2 r + K h p.1 r q ≤ d := hd ⟨r, rfl⟩
      dsimp only
      linarith
    have e := act_full (H := fun x => B p.2 x - B p.2 u) (cK p.1)
      ((hB.continuous p.2).sub continuous_const) bd
    rw [← e]
    have := congrFun (act_shift univ 0 (kerQ (K h p.1)) (pathQ (B p.2)) (-B p.2 u)) q
    simp only [← sub_eq_add_neg] at this
    exact this
  refine Prod.ext (funext fun q => ?_) (funext fun q => ?_)
  · by_cases hq : (q : ℝ) ∈ Icc a u
    · have hq' : q ∈ rats (Icc a u) := hq
      simp only [comp_apply, glue, hq, dite_true, clip_on _ hq', pin, point, pathQ, separatedPair]
      ring
    · have hq' : q ∉ rats (Icc a u) := hq
      simp only [comp_apply, glue, hq, dite_false, clip, indicator_of_notMem hq']
  · by_cases hq : (q : ℝ) ∈ Icc b' e
    · have hq' : q ∈ rats (Icc b' e) := hq
      simp only [comp_apply, glue, hq, dite_true, clip_on _ hq', separatedPair, full, act_pin,
        point]
      simp only [pathQ]
      ring
    · have hq' : q ∉ rats (Icc b' e) := hq
      simp only [comp_apply, glue, hq, dite_false, clip, indicator_of_notMem hq']

omit [IsProbabilityMeasure P] in
/-- Locality with an error of any order. -/
lemma spread_order (hB : TwoSidedMotion Q B) {m : ℕ} {A : ℝ} (hA : 0 ≤ A)
    (la : LocalAgreement P K Q B m A) (bdd : ∀ t ∈ Small, ∀ y : ℝ, ∀ᵐ p : Ω × S ∂P.prod Q,
      BddAbove (range fun x => B p.2 x + K (t ^ 120) p.1 x y)) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Small,
      Spread (kerLaw P K t) (pathLaw Q B) m (half t) (8 * t⁻¹ ^ 81 * t ^ 80) (C * t ^ N) := by
  have un : Unit01 Small (id : ℝ → ℝ) := fun t ht => ⟨ht.1, small_le ht⟩
  obtain ⟨C, c, hC, hc, H⟩ := spread_of hB hA la bdd
  obtain ⟨D, d0, hD⟩ := bad_negl un ((poly_const (8 : ℝ)).mul un (poly_inv un 81)) (C := C) hc N
  refine ⟨D, d0, fun t ht => (H t (8 * t⁻¹ ^ 81) ht ?_).mono le_rfl
    ((Real.le_norm_self _).trans (hD t ht))⟩
  have : 1 ≤ t⁻¹ ^ 81 := one_le_pow₀ (one_le_inv un ht)
  linarith

end One

section Both

variable {Ω₁ Ω₂ S : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace S]
  {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {Q : Measure S} [IsProbabilityMeasure P₁]
  [IsProbabilityMeasure P₂] [IsProbabilityMeasure Q] {K₁ : ℝ → Ω₁ → ℝ → ℝ → ℝ}
  {K₂ : ℝ → Ω₂ → ℝ → ℝ → ℝ} {B : S → ℝ → ℝ}

/-- **The laws of one short step.** -/
theorem kit_order (hB : TwoSidedMotion Q B) (hy : StepHypotheses P₁ K₁ P₂ K₂ Q B)
    (lev : RelativeLevel P₁ K₁ P₂ K₂ Q B 1) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Small, ∀ w l : ℝ, t ^ 72 ≤ w → l ≤ 8 * t⁻¹ ^ 81 * t ^ 80 →
      Kit (kerLaw P₁ K₁ t) (kerLaw P₂ K₂ t) (kerLaw P₂ (transposed K₂) t) (pathLaw Q B) w (half t)
        l (t⁻¹ ^ 120) (C * t ^ N) := by
  obtain ⟨C₁, c₁, S₁⟩ := spread_order hB zero_le_one hy.first.agreement (fun t ht y => by
    filter_upwards [hy.first.output (t ^ 120) 0 (pow_pos ht.1 _)
      (pow_le_one₀ ht.1.le (small_le ht)) (by simp)] with p hp
    simpa using hp.1 y) N
  obtain ⟨C₂, c₂, S₂⟩ := spread_order hB le_rfl hy.agreementReverse (fun t ht y => by
    filter_upwards [attained hy.confinedReverse (pow_pos ht.1 120)
      (pow_le_one₀ ht.1.le (small_le ht)) y] with p ⟨x, hx⟩
    refine ⟨B p.2 x + transposed K₂ (t ^ 120) p.1 x y, ?_⟩
    rintro _ ⟨r, rfl⟩
    exact hx (mem_univ r)) N
  obtain ⟨C₃, H⟩ := lev N
  refine ⟨C₁ + C₂ + |C₃|, by positivity, fun t ht w l hw hl => ?_⟩
  have h0 : 0 < t ^ 120 := pow_pos ht.1 _
  have h1 : t ^ 120 ≤ 1 := pow_le_one₀ ht.1.le (small_le ht)
  have tN : 0 < t ^ N := pow_pos ht.1 _
  have a3 := abs_nonneg C₃
  refine ⟨(S₁ t ht).mono hl (by gcongr; linarith), (S₂ t ht).mono hl (by gcongr; linarith),
    path_sign hB, still_law hB hy.first h0 h1, still_law hB hy.second h0 h1,
    pair_law hB hy.second hy.confinedReverse hy.pair h0 h1, fun a u e c ha hac hcu hue he => ?_⟩
  have e1 : (t ^ 120) ^ (3 / 5 : ℝ) = t ^ 72 := scale_rpow ht.1 72 _ (by norm_num)
  have e2 : (t ^ 120) ^ (-1 : ℝ) = t⁻¹ ^ 120 := by rw [Real.rpow_neg_one, inv_pow]
  have hb : u + (t ^ 120) ^ (3 / 5 : ℝ) ≤ u + w := by rw [e1]; linarith
  have base : TV (C₃ * (t ^ 120) ^ N) ((P₁.prod Q).map (separatedPair K₁ B (t ^ 120) a u e))
      ((P₂.prod Q).map (separatedPair K₂ B (t ^ 120) a u e)) := fun E mE => by
    rw [map_measureReal_apply (separated_meas hB hy.first h0 h1 a u e) mE,
      map_measureReal_apply (separated_meas hB hy.second h0 h1 a u e) mE]
    exact H (t ^ 120) a u e h0 h1 (by rw [e2]; exact ha) (hac.trans hcu) (hb.trans hue)
      (by rw [e2]; exact he) E mE
  have g1 := glue_law hB hy.first h0 h1 (e := e) (⟨hac, hcu⟩ : (c : ℝ) ∈ Icc a u) hb
  have g2 := glue_law hB hy.second h0 h1 (e := e) (⟨hac, hcu⟩ : (c : ℝ) ∈ Icc a u) hb
  have r := base.map (glue_meas (e := e) (⟨hac, hcu⟩ : (c : ℝ) ∈ Icc a u) hb)
  rw [← g1, ← g2] at r
  refine TV.mono r ?_
  have p1 : (t ^ 120) ^ N ≤ t ^ N := by
    gcongr
    calc t ^ 120 ≤ t ^ 1 := pow_le_pow_of_le_one ht.1.le (small_le ht) (by norm_num)
      _ = t := pow_one t
  have p2 : 0 ≤ (t ^ 120) ^ N := by positivity
  calc C₃ * (t ^ 120) ^ N ≤ |C₃| * t ^ N := by
        refine (mul_le_mul_of_nonneg_right (le_abs_self _) p2).trans ?_
        gcongr
    _ ≤ (C₁ + C₂ + |C₃|) * t ^ N := by gcongr; linarith

end Both

end TetrominoDeposition.Goe.Jump
