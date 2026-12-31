/-
Le Chen. T:goe-flat: the outputs on up to three separated intervals agree with the
outputs of independent copies on the enlarged windows. From the agreement of the kernels on
rectangles and the bound on the maximizers of one step (`StepTail`, a hypothesis here). Book,
Chapter 18.
-/
module

public import TetrominoDeposition.Goe.DriftTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Goe.Supply

/-! ### Escaping maximizers, on the rational sites -/

/-- At some rational output y in [a,a+l] some rational input beats all rational inputs within ρ. -/
def Stray (a l ρ : ℝ) : Set ((ℝ → ℝ → ℝ) × (ℝ → ℝ)) :=
  {p | ∃ x y : ℚ, (y : ℝ) ∈ Icc a (a + l) ∧ ∀ z : ℚ, |(z : ℝ) - y| ≤ ρ →
    p.2 z + p.1 z y < p.2 x + p.1 x y}

lemma stray_meas (a l ρ : ℝ) : MeasurableSet (Stray a l ρ) := by
  have v (x y : ℚ) : Measurable fun p : (ℝ → ℝ → ℝ) × (ℝ → ℝ) => p.2 x + p.1 x y :=
    ((measurable_pi_apply (x : ℝ)).comp measurable_snd).add
      ((measurable_pi_apply (y : ℝ)).comp ((measurable_pi_apply (x : ℝ)).comp measurable_fst))
  refine measurableSet_setOfPred.2 (Measurable.exists fun x => Measurable.exists fun y =>
    measurable_const.and (Measurable.forall fun z => measurable_const.imp ?_))
  exact measurableSet_setOfPred.1 (measurableSet_lt (v z y) (v x y))

lemma rat_near {a l y : ℝ} (hl : 0 < l) (hy : y ∈ Icc a (a + l)) :
    y ∈ closure {x | x ∈ Icc a (a + l) ∧ ∃ q : ℚ, (q : ℝ) = x} := by
  have h1 : Icc a (a + l) = closure (Ioo a (a + l)) := (closure_Ioo (by linarith)).symm
  rw [h1] at hy
  refine closure_minimal (fun x hx => ?_) isClosed_closure hy
  have d := (Rat.isDenseEmbedding_coe_real.dense).open_subset_closure_inter
    (isOpen_Ioo (a := a) (b := a + l)) hx
  refine closure_mono ?_ d
  rintro y ⟨hy, q, rfl⟩
  exact ⟨Ioo_subset_Icc_self hy, q, rfl⟩

variable {k : ℝ → ℝ → ℝ} {H : ℝ → ℝ}

lemma value_cont (hk : Continuous (uncurry k)) (hH : Continuous H) :
    Continuous fun p : ℝ × ℝ => H p.1 + k p.1 p.2 :=
  (hH.comp continuous_fst).add hk

/-- An input that beats all inputs within 2ρ is seen on the rational sites. -/
lemma stray_of_escape (hk : Continuous (uncurry k)) (hH : Continuous H) {a l ρ x y : ℝ}
    (hl : 0 < l) (hρ : 0 < ρ) (hy : y ∈ Icc a (a + l))
    (h : ∀ z, |z - y| ≤ 2 * ρ → H z + k z y < H x + k x y) : (k, H) ∈ Stray a l ρ := by
  have c := value_cont hk hH
  have ev : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, y), ∀ z ∈ Icc (y - 2 * ρ) (y + 2 * ρ),
      H z + k z p.2 < H p.1 + k p.1 p.2 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun z hz => ?_
    have c1 : Continuous fun r : (ℝ × ℝ) × ℝ => H r.2 + k r.2 r.1.2 :=
      c.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
    have c2 : Continuous fun r : (ℝ × ℝ) × ℝ => H r.1.1 + k r.1.1 r.1.2 := c.comp continuous_fst
    exact (isOpen_lt c1 c2).mem_nhds (h z (abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩))
  have near : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, y), |p.2 - y| < ρ := by
    have c3 : Continuous fun p : ℝ × ℝ => |p.2 - y| := by fun_prop
    exact (isOpen_lt c3 continuous_const).mem_nhds (by simpa using hρ)
  have cl : (x, y) ∈ closure ({x | ∃ q : ℚ, (q : ℝ) = x} ×ˢ
      {x | x ∈ Icc a (a + l) ∧ ∃ q : ℚ, (q : ℝ) = x}) := by
    rw [closure_prod_eq]
    exact ⟨Rat.isDenseEmbedding_coe_real.dense x, rat_near hl hy⟩
  obtain ⟨⟨x', y'⟩, ⟨⟨q, hq⟩, hy', r, hr⟩, e1, e2⟩ :=
    ((mem_closure_iff_frequently.1 cl).and_eventually (ev.and near)).exists
  simp only at hq hr hy' e1 e2
  subst hq hr
  refine ⟨q, r, hy', fun z hz => e1 z ?_⟩
  have := abs_le.1 hz
  have := abs_lt.1 e2
  constructor <;> linarith

/-- When the maxima are attained and all maximizers are within ρ, nothing is seen. -/
lemma not_stray (hk : Continuous (uncurry k)) (hH : Continuous H) {a l ρ : ℝ} (hρ : 0 < ρ)
    (h : ∀ y ∈ Icc a (a + l), (∃ x, IsMaxOn (fun x => H x + k x y) univ x) ∧
      ∀ x, IsMaxOn (fun x => H x + k x y) univ x → |x - y| ≤ ρ) : (k, H) ∉ Stray a l ρ := by
  rintro ⟨x, y, hy, hz⟩
  obtain ⟨⟨m, hm⟩, near⟩ := h y hy
  have c : Continuous fun z => H z + k z y :=
    (value_cont hk hH).comp (continuous_id.prodMk continuous_const)
  have cl : m ∈ closure {z | z ∈ Icc ((y : ℝ) - ρ) (y - ρ + 2 * ρ) ∧ ∃ q : ℚ, (q : ℝ) = z} := by
    have := abs_le.1 (near m hm)
    exact rat_near (by linarith) ⟨by linarith, by linarith⟩
  have le1 : H m + k m y ≤ H x + k x y := by
    refine closure_minimal (s := {z | z ∈ Icc ((y : ℝ) - ρ) (y - ρ + 2 * ρ) ∧
      ∃ q : ℚ, (q : ℝ) = z}) (t := {z | H z + k z y ≤ H x + k x y}) ?_
      (isClosed_le c continuous_const) cl
    rintro _ ⟨hq, q, rfl⟩
    exact (hz q (abs_le.2 ⟨by linarith [hq.1], by linarith [hq.2]⟩)).le
  have mx : IsMaxOn (fun x => H x + k x y) univ (x : ℝ) := fun z _ => (hm (mem_univ z)).trans le1
  exact lt_irrefl _ (hz x (near x mx))

/-! ### Equal outputs -/

/-- Suprema of two cofinal families are equal, also without a bound. -/
lemma sup_eq {ι κ : Type*} [Nonempty ι] [Nonempty κ] {f : ι → ℝ} {g : κ → ℝ}
    (h1 : ∀ i, ∃ j, f i ≤ g j) (h2 : ∀ j, ∃ i, g j ≤ f i) : ⨆ i, f i = ⨆ j, g j := by
  by_cases b : BddAbove (range g)
  · have b' : BddAbove (range f) := by
      obtain ⟨M, hM⟩ := b
      refine ⟨M, ?_⟩
      rintro _ ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := h1 i
      exact hj.trans (hM ⟨j, rfl⟩)
    refine le_antisymm (ciSup_le fun i => ?_) (ciSup_le fun j => ?_)
    · obtain ⟨j, hj⟩ := h1 i
      exact hj.trans (le_ciSup b j)
    · obtain ⟨i, hi⟩ := h2 j
      exact hi.trans (le_ciSup b' i)
  · have b' : ¬ BddAbove (range f) := by
      rintro ⟨M, hM⟩
      refine b ⟨M, ?_⟩
      rintro _ ⟨j, rfl⟩
      obtain ⟨i, hi⟩ := h2 j
      exact hi.trans (hM ⟨i, rfl⟩)
    rw [Real.iSup_of_not_bddAbove b, Real.iSup_of_not_bddAbove b']

lemma stay (hk : Continuous (uncurry k)) (hH : Continuous H) {a l ρ y : ℝ} (hl : 0 < l)
    (hρ : 0 < ρ) (hy : y ∈ Icc a (a + l)) (h : (k, H) ∉ Stray a l ρ) (x : ℝ) :
    ∃ z, |z - y| ≤ 2 * ρ ∧ H x + k x y ≤ H z + k z y := by
  by_contra c
  push Not at c
  exact h (stray_of_escape hk hH hl hρ hy c)

/-- If neither kernel has an escaping maximizer and the kernels agree near y, the full output of
the first is the output of the second on any window that contains the sites near y. -/
theorem output_eq {k' : ℝ → ℝ → ℝ} (hk : Continuous (uncurry k)) (hk' : Continuous (uncurry k'))
    (hH : Continuous H) {a l ρ y : ℝ} (hl : 0 < l) (hρ : 0 < ρ) (hy : y ∈ Icc a (a + l))
    (h : (k, H) ∉ Stray a l ρ) (h' : (k', H) ∉ Stray a l ρ)
    (e : ∀ x, |x - y| ≤ 2 * ρ → k x y = k' x y) {W : Set ℝ} (hW : ∀ x, |x - y| ≤ 2 * ρ → x ∈ W) :
    fullOutput k H y = windowOutput k' W H y := by
  have : Nonempty W := ⟨⟨y, hW y (by simpa using hρ.le)⟩⟩
  refine sup_eq (fun x => ?_) fun x => ?_
  · obtain ⟨z, hz, le⟩ := stay hk hH hl hρ hy h x
    exact ⟨⟨z, hW z hz⟩, by rw [← e z hz]; exact le⟩
  · obtain ⟨z, hz, le⟩ := stay hk' hH hl hρ hy h' x
    exact ⟨z, by rw [e z hz]; exact le⟩

/-! ### The probability of an escape -/

variable {Ω S T : Type} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T]
  {P : Measure Ω} {Q : Measure S} {U : Measure T} [IsProbabilityMeasure P]
  [IsProbabilityMeasure Q] [IsProbabilityMeasure U]

omit [IsProbabilityMeasure P] [IsProbabilityMeasure U] in
/-- The events of kernels with the same law have the same probability. -/
lemma stray_transfer {κ : T → ℝ → ℝ → ℝ} {k₀ : Ω → ℝ → ℝ → ℝ} (h : IdentDistrib κ k₀ U P)
    {F : S → ℝ → ℝ} (hF : Measurable F) (a l ρ : ℝ) :
    (U.prod Q) {p | (κ p.1, F p.2) ∈ Stray a l ρ} =
      (P.prod Q) {p | (k₀ p.1, F p.2) ∈ Stray a l ρ} := by
  have e1 := Measure.map_prod_map_of_aemeasurable U Q h.aemeasurable_fst hF.aemeasurable
  have e2 := Measure.map_prod_map_of_aemeasurable P Q h.aemeasurable_snd hF.aemeasurable
  have m1 : AEMeasurable (Prod.map κ F) (U.prod Q) :=
    (h.aemeasurable_fst.comp_fst).prodMk (hF.aemeasurable.comp_snd)
  have m2 : AEMeasurable (Prod.map k₀ F) (P.prod Q) :=
    (h.aemeasurable_snd.comp_fst).prodMk (hF.aemeasurable.comp_snd)
  change (U.prod Q) (Prod.map κ F ⁻¹' _) = (P.prod Q) (Prod.map k₀ F ⁻¹' _)
  rw [← Measure.map_apply_of_aemeasurable m1 (stray_meas a l ρ),
    ← Measure.map_apply_of_aemeasurable m2 (stray_meas a l ρ), ← e1, ← e2, h.map_eq]

/-- The rate of the exponential in the final bound. -/
lemma exponents {τ D R : ℝ} (n : ℕ) (hτ : 0 < τ) (hD : 0 < D) (hR : 1 ≤ R) {c₁ : ℝ}
    (hc₁ : 0 < c₁) :
    let c₃ := (2 * D) ^ (-(1 / ((n : ℝ) + 1)))
    let c := min c₁ (min (τ / ((n : ℝ) + 1)) c₃)
    let u := c₃ * R ^ (τ / ((n : ℝ) + 1))
    0 < c ∧ c * R ^ c ≤ c₁ * R ^ c₁ ∧ c * R ^ c ≤ u ∧ (1 ≤ u → D * u ^ n ≤ R ^ τ / 2) := by
  intro c₃ c u
  have N : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h3 : 0 < c₃ := by positivity
  have hc : 0 < c := lt_min hc₁ (lt_min (by positivity) h3)
  have R0 : 0 < R := by linarith
  refine ⟨hc, ?_, ?_, fun hu => ?_⟩
  · exact mul_le_mul (min_le_left _ _) (Real.rpow_le_rpow_of_exponent_le hR (min_le_left _ _))
      (by positivity) hc₁.le
  · exact mul_le_mul ((min_le_right _ _).trans (min_le_right _ _))
      (Real.rpow_le_rpow_of_exponent_le hR ((min_le_right _ _).trans (min_le_left _ _)))
      (by positivity) h3.le
  · have e : u ^ (n + 1) = R ^ τ / (2 * D) := by
      have a1 : c₃ ^ (n + 1) = (2 * D)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_neg_one]
        congr 1; push_cast; field_simp
      have a2 : (R ^ (τ / ((n : ℝ) + 1))) ^ (n + 1) = R ^ τ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul R0.le]
        congr 1; push_cast; field_simp
      rw [mul_pow, a1, a2]; field_simp
    calc D * u ^ n ≤ D * u ^ (n + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu n.le_succ) hD.le
      _ = R ^ τ / 2 := by rw [e]; field_simp

omit [IsProbabilityMeasure P] in
/-- **Agreement of the outputs on windows**, for a kernel with agreement on rectangles. -/
theorem local_agreement {k : ℝ → Ω → ℝ → ℝ → ℝ} {V : ℝ≥0} (t : StepTail P k V)
    (cont : ∀ h : ℝ, 0 < h → ∀ ω, Continuous (uncurry (k h ω))) (rect : RectangleAgreement P k)
    {B : S → ℝ → ℝ} (hB : LineBrownian Q V B) {m : ℕ} (hm : m ≤ 3) (A : ℝ) :
    LocalAgreement P k Q B m A := by
  obtain ⟨C₁, c₁, τ, hC₁, hc₁, hτ, hτ1, G⟩ := rect
  obtain ⟨D, n, hD, H⟩ := t |A|
  let c₃ := (2 * D) ^ (-(1 / ((n : ℝ) + 1)))
  let c := min c₁ (min (τ / ((n : ℝ) + 1)) c₃)
  have hc : 0 < c := (exponents n hτ hD le_rfl hc₁).1
  refine ⟨6 * D + C₁ + Real.exp 1, c, by positivity, hc, ?_⟩
  intro h θ M R hh h1 hθ hM hR N a b hN len W sep
  obtain ⟨T, iT, U, iU, κ, copy, cκ, cc, lκ, lc, ind, bad⟩ :=
    G h M R hh h1 hM hR N a b (hN.trans hm) len sep
  refine ⟨T, iT, U, iU, κ, copy, cκ, cc, lκ, lc, ind, ?_⟩
  obtain ⟨-, x1, x2, x3⟩ := exponents n hτ hD hR hc₁
  set u := c₃ * R ^ (τ / ((n : ℝ) + 1)) with hu
  have x1 : c * R ^ c ≤ c₁ * R ^ c₁ := x1
  have x2 : c * R ^ c ≤ u := x2
  have R0 : 0 < R := by linarith
  set r := h ^ (2 / 3 : ℝ) with hr
  have r0 : 0 < r := by positivity
  rcases lt_or_ge u 1 with small | u1
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : Real.exp (-1) ≤ Real.exp (-(c * R ^ c)) := Real.exp_le_exp.2 (by linarith)
    have e2 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
    have e3 : Real.exp 1 ≤ (6 * D + C₁ + Real.exp 1) * (M + 1) := by
      nlinarith [Real.exp_pos 1, mul_pos hD (by linarith : 0 < M + 1),
        mul_pos hC₁ (by linarith : 0 < M + 1), mul_nonneg (Real.exp_pos 1).le (by linarith : 0 ≤ M)]
    exact e2.symm.le.trans
      (mul_le_mul e3 e1 (Real.exp_pos _).le ((Real.exp_pos 1).le.trans e3))
  have dist := x3 u1
  set ρ := R ^ τ * r / 2 with hρd
  have ρ0 : 0 < ρ := by positivity
  have dist' : D * r * u ^ n ≤ ρ := by rw [hρd]; nlinarith
  let F : S → ℝ → ℝ := fun s x => B s x + θ * x
  have cF (s : S) : Continuous (F s) := (hB.continuous s).add (by fun_prop)
  have mF : Measurable F := measurable_pi_iff.2 fun x =>
    ((measurable_pi_apply x).comp hB.measurable).add_const _
  have lip : LipschitzWith ‖θ‖₊ fun x : ℝ => θ * x := LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]; rfl
  have hA : (‖θ‖₊ : ℝ) * h ^ (1 / 3 : ℝ) ≤ |A| := by
    have p1 : h ^ (1 / 3 : ℝ) ≤ 1 := Real.rpow_le_one hh.le h1 (by norm_num)
    have p2 : (‖θ‖₊ : ℝ) ≤ |A| := by
      rw [coe_nnNorm, Real.norm_eq_abs]; exact hθ.trans (le_abs_self A)
    calc (‖θ‖₊ : ℝ) * h ^ (1 / 3 : ℝ) ≤ ‖θ‖₊ * 1 :=
          mul_le_mul_of_nonneg_left p1 (NNReal.coe_nonneg _)
      _ ≤ |A| := by linarith
  let δ : ℝ≥0∞ := ENNReal.ofReal (D * Real.exp (-u))
  have base (s : ℝ) : (P.prod Q) {p | (k h p.1, F p.2) ∈ Stray s r ρ} ≤ δ := by
    refine le_trans (measure_mono ?_) (H S Q B hB _ _ lip h s u hh hA u1)
    intro q hq good
    refine not_stray (cont h hh q.1) (cF q.2) ρ0 (fun y hy => ?_) hq
    obtain ⟨⟨x, -, hx⟩, -, near⟩ := good y hy univ isClosed_univ (mem_univ y)
    exact ⟨⟨x, hx⟩, fun x hx => (near x (mem_univ x) hx).trans dist'⟩
  have law {lam : T → ℝ → ℝ → ℝ} (hl : IdentDistrib lam (k h) U P) (s : ℝ) :
      (U.prod Q) {p | (lam p.1, F p.2) ∈ Stray s r ρ} ≤ δ :=
    (stray_transfer hl mF s r ρ).trans_le (base s)
  let cell (i : Fin N) (j : Fin (⌊M⌋₊ + 1)) : ℝ := a i + (j : ℕ) * r
  let X : Set T := {x | ¬ ∀ i, ∀ y ∈ Icc (a i) (b i), ∀ z : ℝ,
    |z - y| ≤ R ^ τ * r → κ x z y = copy i x z y}
  have cover : {p : T × S | ¬ ∀ i, ∀ y ∈ Icc (a i) (b i),
      fullOutput (κ p.1) (F p.2) y = windowOutput (copy i p.1) (W i) (F p.2) y} ⊆
      (X ×ˢ univ) ∪ ⋃ i : Fin N, ⋃ j : Fin (⌊M⌋₊ + 1),
        ({p | (κ p.1, F p.2) ∈ Stray (cell i j) r ρ} ∪
          {p | (copy i p.1, F p.2) ∈ Stray (cell i j) r ρ}) := by
    intro p hp
    by_contra c
    simp only [mem_union, mem_prod, mem_univ, and_true, mem_iUnion, not_or, not_exists] at c
    obtain ⟨c1, c2⟩ := c
    have c1 : ∀ i, ∀ y ∈ Icc (a i) (b i), ∀ z : ℝ,
      |z - y| ≤ R ^ τ * r → κ p.1 z y = copy i p.1 z y := not_not.1 c1
    refine hp fun i y hy => ?_
    have d0 : 0 ≤ (y - a i) / r := div_nonneg (by linarith [hy.1]) r0.le
    have dM : (y - a i) / r ≤ M := (div_le_iff₀ r0).2 (by linarith [hy.2, (len i).2])
    let j : Fin (⌊M⌋₊ + 1) := ⟨⌊(y - a i) / r⌋₊, Nat.lt_succ_of_le (Nat.floor_le_floor dM)⟩
    have hj : y ∈ Icc (cell i j) (cell i j + r) := by
      have f1 := (le_div_iff₀ r0).1 (Nat.floor_le d0)
      have f2 := (div_lt_iff₀ r0).1 (Nat.lt_floor_add_one ((y - a i) / r))
      constructor
      · change a i + (⌊(y - a i) / r⌋₊ : ℝ) * r ≤ y
        linarith
      · change y ≤ a i + (⌊(y - a i) / r⌋₊ : ℝ) * r + r
        linarith
    have two : 2 * ρ = R ^ τ * r := by rw [hρd]; ring
    have inW (z : ℝ) (hz : |z - y| ≤ 2 * ρ) : z ∈ W i := by
      have g : R ^ τ * r ≤ R * r := by
        refine mul_le_mul_of_nonneg_right ?_ r0.le
        simpa using Real.rpow_le_rpow_of_exponent_le hR hτ1.le
      have := abs_le.1 (hz.trans (two.le.trans g))
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    exact output_eq (cκ p.1) (cc i p.1) (cF p.2) r0 ρ0 hj (c2 i j).1 (c2 i j).2
      (fun z hz => c1 i y hy z (two ▸ hz)) inW
  refine (measure_mono cover).trans ((measure_union_le _ _).trans ?_)
  have part1 : (U.prod Q) (X ×ˢ univ) ≤
      ENNReal.ofReal (C₁ * (M + 1) * Real.exp (-(c₁ * R ^ c₁))) := by
    rw [Measure.prod_prod, measure_univ, mul_one]
    exact bad
  have part2 : (U.prod Q) (⋃ i : Fin N, ⋃ j : Fin (⌊M⌋₊ + 1),
        ({p | (κ p.1, F p.2) ∈ Stray (cell i j) r ρ} ∪
          {p | (copy i p.1, F p.2) ∈ Stray (cell i j) r ρ})) ≤
      ENNReal.ofReal (6 * D * (M + 1) * Real.exp (-u)) := by
    refine (measure_iUnion_fintype_le _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => (measure_iUnion_fintype_le _ _).trans
      (Finset.sum_le_sum fun j _ => (measure_union_le _ _).trans
        (add_le_add (law lκ _) (law (lc i) _)))).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have e : (N : ℝ≥0∞) * (((⌊M⌋₊ + 1 : ℕ) : ℝ≥0∞) * (δ + δ)) =
        ENNReal.ofReal (N * (((⌊M⌋₊ + 1 : ℕ) : ℝ) * (2 * (D * Real.exp (-u))))) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, two_mul,
        ENNReal.ofReal_add (by positivity) (by positivity)]
    rw [e]
    refine ENNReal.ofReal_le_ofReal ?_
    have n3 : (N : ℝ) ≤ 3 := by exact_mod_cast hN.trans hm
    have f : ((⌊M⌋₊ + 1 : ℕ) : ℝ) ≤ M + 1 := by
      push_cast; linarith [Nat.floor_le (by linarith : 0 ≤ M)]
    have p0 : 0 ≤ D * Real.exp (-u) := by positivity
    calc (N : ℝ) * (((⌊M⌋₊ + 1 : ℕ) : ℝ) * (2 * (D * Real.exp (-u))))
        ≤ 3 * ((M + 1) * (2 * (D * Real.exp (-u)))) := by gcongr
      _ = _ := by ring
  refine (add_le_add part1 part2).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 : Real.exp (-(c₁ * R ^ c₁)) ≤ Real.exp (-(c * R ^ c)) := Real.exp_le_exp.2 (by linarith)
  have e2 : Real.exp (-u) ≤ Real.exp (-(c * R ^ c)) := Real.exp_le_exp.2 (by linarith)
  have M1 : 0 ≤ M + 1 := by linarith
  calc C₁ * (M + 1) * Real.exp (-(c₁ * R ^ c₁)) + 6 * D * (M + 1) * Real.exp (-u)
      ≤ C₁ * (M + 1) * Real.exp (-(c * R ^ c)) + 6 * D * (M + 1) * Real.exp (-(c * R ^ c)) := by
        gcongr
    _ ≤ _ := by
        nlinarith [mul_nonneg (mul_nonneg (Real.exp_pos 1).le M1) (Real.exp_pos (-(c * R ^ c))).le]

end TetrominoDeposition.Goe.Supply
