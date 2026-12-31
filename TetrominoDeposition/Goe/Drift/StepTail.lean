/-
Le Chen. T:goe-flat: the bound on one step (`StepTailTarget`), from the growth of
Brownian motion on the whole line (`LineGrowth`). Book, Chapter 18.
-/
module

public import TetrominoDeposition.Goe.DriftTarget
public import TetrominoDeposition.Goe.BrownianLineTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Goe.Drift

/-! ### One realization

α = h^(1/3), so the length of the output interval is α² and h = α³. -/

/-- The kernel k and the path b are good at the level u on [a,a+α²]. -/
structure Good (k : ℝ → ℝ → ℝ) (b : ℝ → ℝ) (α a u c C G : ℝ) (n : ℕ) : Prop where
  strip : ∀ y ∈ Icc a (a + α ^ 2), ∀ x : ℝ,
    -(C * ((y - x) ^ 2 / α ^ 3)) - C * α * u ^ n ≤ k x y ∧
      k x y ≤ -(c * ((y - x) ^ 2 / α ^ 3)) + C * α * u ^ n
  growth : ∀ z : ℝ, |b z - b a| ≤ G * √u * (α + |z - a| / α)

variable {k : ℝ → ℝ → ℝ} {b g : ℝ → ℝ} {α a u c C G M : ℝ} {n : ℕ} {A : ℝ≥0}

/-- The constant L of the linear terms. -/
def slope (C G M : ℝ) : ℝ := 4 * G + |M| + 2 * C

/-- The gain of the input z over the input y, on the scale of the step. -/
lemma gain (q : Good k b α a u c C G n) (hα : 0 < α) (hC : 0 < C) (hG : 0 < G) (hu : 1 ≤ u)
    (lip : LipschitzWith A g) (hA : A * α ≤ M) {y : ℝ} (hy : y ∈ Icc a (a + α ^ 2)) (z : ℝ) :
    b z + g z + k z y - (b y + g y) + C * α * u ^ n ≤
      α * (slope C G M * u ^ (n + 1) * (1 + |z - y| / α ^ 2) - c * (|z - y| / α ^ 2) ^ 2) := by
  set t := |z - y| / α ^ 2 with ht
  have t0 : 0 ≤ t := by positivity
  have d : |z - y| = t * α ^ 2 := by rw [ht]; field_simp
  have su : √u ≤ u := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have un : u ^ n ≤ u ^ (n + 1) := pow_le_pow_right₀ hu n.le_succ
  have u1 : u ≤ u ^ (n + 1) := le_self_pow₀ hu (by omega)
  have U1 : 1 ≤ u ^ (n + 1) := one_le_pow₀ hu
  set U := u ^ (n + 1)
  have ya : |y - a| ≤ α ^ 2 := by rw [abs_of_nonneg (by linarith [hy.1])]; linarith [hy.2]
  have za : |z - a| ≤ t * α ^ 2 + α ^ 2 := by
    rw [← d]
    calc |z - a| = |(z - y) + (y - a)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  have bz : |b z - b a| ≤ G * U * (α * (2 + t)) := by
    refine (q.growth z).trans (mul_le_mul (mul_le_mul_of_nonneg_left (su.trans u1) hG.le) ?_
      (by positivity) (by positivity))
    have : |z - a| / α ≤ (t * α ^ 2 + α ^ 2) / α := by gcongr
    have e : (t * α ^ 2 + α ^ 2) / α = α * (1 + t) := by field_simp; ring
    linarith
  have by' : |b y - b a| ≤ G * U * (α * 2) := by
    refine (q.growth y).trans (mul_le_mul (mul_le_mul_of_nonneg_left (su.trans u1) hG.le) ?_
      (by positivity) (by positivity))
    have : |y - a| / α ≤ α ^ 2 / α := by gcongr
    have e : α ^ 2 / α = α := by field_simp
    linarith
  have gz : g z - g y ≤ |M| * (α * t) := by
    have h := lip.dist_le_mul z y
    rw [Real.dist_eq, Real.dist_eq, d] at h
    calc g z - g y ≤ |g z - g y| := le_abs_self _
      _ ≤ A * (t * α ^ 2) := h
      _ = A * α * (α * t) := by ring
      _ ≤ |M| * (α * t) := mul_le_mul_of_nonneg_right (hA.trans (le_abs_self M)) (by positivity)
  have kz : k z y ≤ -(c * (α * t ^ 2)) + C * α * U := by
    have h := (q.strip y hy z).2
    have e : (y - z) ^ 2 / α ^ 3 = α * t ^ 2 := by
      rw [← sq_abs, abs_sub_comm, d]; field_simp
    rw [e] at h
    have : C * α * u ^ n ≤ C * α * U := by gcongr
    linarith
  have k1 : C * α * u ^ n ≤ C * α * U := by gcongr
  have b1 := (abs_le.1 bz).2
  have b2 := (abs_le.1 by').1
  have m1 : |M| * (α * t) ≤ |M| * (α * t) * U := le_mul_of_one_le_right (by positivity) U1
  have r1 : 0 ≤ |M| * α * U := by positivity
  have r2 : 0 ≤ G * U * (α * t) := by positivity
  have r3 : 0 ≤ C * α * U * t := by positivity
  unfold slope
  nlinarith

lemma slope_pos (hC : 0 < C) (hG : 0 < G) : 0 < slope C G M := by
  unfold slope; positivity

/-- The radius of the maximizers on the scale of the step. -/
def reach (c C G M : ℝ) : ℝ := 1 + 2 * slope C G M / c

lemma far_lt (q : Good k b α a u c C G n) (hα : 0 < α) (hc : 0 < c) (hC : 0 < C) (hG : 0 < G)
    (hu : 1 ≤ u) (lip : LipschitzWith A g) (hA : A * α ≤ M) {y : ℝ} (hy : y ∈ Icc a (a + α ^ 2))
    {z : ℝ} (hz : reach c C G M * α ^ 2 * u ^ (n + 1) < |z - y|) :
    b z + g z + k z y < b y + g y + k y y := by
  have h := gain q hα hC hG hu lip hA hy z
  have L0 := slope_pos (M := M) hC hG
  have U1 : 1 ≤ u ^ (n + 1) := one_le_pow₀ hu
  set U := u ^ (n + 1)
  set t := |z - y| / α ^ 2 with ht
  set L := slope C G M
  have ht' : reach c C G M * U < t := by
    rw [ht, lt_div_iff₀ (by positivity)]; linarith
  have q0 : 0 ≤ 2 * L / c := by positivity
  have t1 : 1 < t := lt_of_le_of_lt (by unfold reach; nlinarith) ht'
  have t2 : 2 * L * U < c * t := by
    have : 2 * L / c * U < t := lt_of_le_of_lt (by unfold reach; nlinarith) ht'
    calc 2 * L * U = c * (2 * L / c * U) := by field_simp
      _ < c * t := by gcongr
  have neg : L * U * (1 + t) - c * t ^ 2 < 0 := by nlinarith [mul_pos L0 (by linarith : 0 < U)]
  have ky := (q.strip y hy y).1
  have : α * (L * U * (1 + t) - c * t ^ 2) < 0 := mul_neg_of_pos_of_neg hα neg
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    mul_zero, neg_zero, zero_sub] at ky
  linarith

/-- **One good realization**: the maxima are attained, with bounds on the current and on the
maximizers, for all outputs in the interval and all closed windows. -/
theorem good_step (q : Good k b α a u c C G n) (hα : 0 < α) (hc : 0 < c) (hC : 0 < C)
    (hG : 0 < G) (hu : 1 ≤ u) (lip : LipschitzWith A g) (hA : A * α ≤ M)
    (hk : Continuous (uncurry k)) (hb : Continuous b) {y : ℝ} (hy : y ∈ Icc a (a + α ^ 2))
    {W : Set ℝ} (hW : IsClosed W) (hyW : y ∈ W) :
    (∃ x ∈ W, IsMaxOn (fun x => b x + g x + k x y) W x) ∧
      |windowOutput k W (fun x => b x + g x) y - (b y + g y)| ≤
        (slope C G M + slope C G M ^ 2 / (4 * c)) * α * (u ^ (n + 1)) ^ 2 ∧
      ∀ x ∈ W, IsMaxOn (fun x => b x + g x + k x y) W x →
        |x - y| ≤ reach c C G M * α ^ 2 * u ^ (n + 1) := by
  have L0 := slope_pos (M := M) hC hG
  have cont : Continuous fun x => b x + g x + k x y :=
    (hb.add lip.continuous).add (hk.comp (continuous_id.prodMk continuous_const))
  have far {z : ℝ} (hz : reach c C G M * α ^ 2 * u ^ (n + 1) < |z - y|) :=
    far_lt q hα hc hC hG hu lip hA hy hz
  have U1 : 1 ≤ u ^ (n + 1) := one_le_pow₀ hu
  have r0 : 0 ≤ reach c C G M * α ^ 2 * u ^ (n + 1) := by unfold reach; positivity
  set ρ := reach c C G M * α ^ 2 * u ^ (n + 1)
  have ex : ∃ x ∈ W, IsMaxOn (fun x => b x + g x + k x y) W x := by
    have cpt : IsCompact (W ∩ Icc (y - ρ) (y + ρ)) := isCompact_Icc.inter_left hW
    obtain ⟨x, hx, mx⟩ := cpt.exists_isMaxOn ⟨y, hyW, by linarith, by linarith⟩ cont.continuousOn
    refine ⟨x, hx.1, fun z hz => ?_⟩
    by_cases f : |z - y| ≤ ρ
    · have := abs_le.1 f
      exact mx ⟨hz, by linarith, by linarith⟩
    · exact (far (not_le.1 f)).le.trans (mx ⟨hyW, by linarith, by linarith⟩)
  refine ⟨ex, ?_, fun x _ mx => ?_⟩
  · obtain ⟨x, hx, mx⟩ := ex
    have : Nonempty W := ⟨⟨y, hyW⟩⟩
    have e : windowOutput k W (fun x => b x + g x) y = b x + g x + k x y := by
      refine le_antisymm (ciSup_le fun z => mx z.2) ?_
      exact le_ciSup (f := fun z : W => b z + g z + k z y)
        ⟨_, by rintro _ ⟨z, rfl⟩; exact mx z.2⟩ ⟨x, hx⟩
    have up := gain q hα hC hG hu lip hA hy x
    have lo : b y + g y + k y y ≤ b x + g x + k x y := mx hyW
    have ky := (q.strip y hy y).1
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      mul_zero, neg_zero, zero_sub] at ky
    have un : u ^ n ≤ u ^ (n + 1) := pow_le_pow_right₀ hu n.le_succ
    have p0 : 0 ≤ C * α * u ^ n := by positivity
    set U := u ^ (n + 1)
    set t := |x - y| / α ^ 2
    set L := slope C G M with hL
    have UU : U ≤ U ^ 2 := le_self_pow₀ U1 (by norm_num)
    have sq : L * U * (1 + t) - c * t ^ 2 ≤ (L + L ^ 2 / (4 * c)) * U ^ 2 := by
      have s1 : L * U * t - c * t ^ 2 ≤ L ^ 2 / (4 * c) * U ^ 2 := by
        have : L ^ 2 / (4 * c) * U ^ 2 - (L * U * t - c * t ^ 2) =
            c * (t - L * U / (2 * c)) ^ 2 := by field_simp; ring
        have : 0 ≤ c * (t - L * U / (2 * c)) ^ 2 := by positivity
        linarith
      have s2 : L * U ≤ L * U ^ 2 := by gcongr
      nlinarith
    have LC : C ≤ L + L ^ 2 / (4 * c) := by
      have : 0 ≤ L ^ 2 / (4 * c) := by positivity
      have : C ≤ L := by rw [hL]; unfold slope; linarith [abs_nonneg M]
      linarith
    have lowb : C * α * u ^ n ≤ (L + L ^ 2 / (4 * c)) * α * U ^ 2 := by
      have := un.trans UU
      gcongr
    have upb : α * (L * U * (1 + t) - c * t ^ 2) ≤ (L + L ^ 2 / (4 * c)) * α * U ^ 2 := by
      calc _ ≤ α * ((L + L ^ 2 / (4 * c)) * U ^ 2) := by gcongr
        _ = _ := by ring
    rw [e, abs_le]
    constructor <;> linarith
  · by_contra f
    exact absurd (mx hyW) (not_le.2 (far (not_le.1 f)))

/-! ### The probability -/

lemma cube {h : ℝ} (hh : 0 < h) :
    h ^ (2 / 3 : ℝ) = (h ^ (1 / 3 : ℝ)) ^ 2 ∧ h = (h ^ (1 / 3 : ℝ)) ^ 3 := by
  constructor
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le]; norm_num

theorem stepTail_of_growth (gr : LineGrowth) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℝ → Ω → ℝ → ℝ → ℝ} (V : ℝ≥0)
    (cont : ∀ h : ℝ, 0 < h → ∀ ω, Continuous (uncurry (k h ω))) (strip : QuadraticStrip P k) :
    StepTail P k V := by
  obtain ⟨c, C, n, hc, hC, hs⟩ := strip
  obtain ⟨G, hG, hg⟩ := gr V
  intro M
  have L0 := slope_pos (M := M) hC hG
  have R0 : 0 < reach c C G M := by unfold reach; positivity
  set D₁ := slope C G M + slope C G M ^ 2 / (4 * c)
  have D0 : 0 < D₁ := by positivity
  refine ⟨D₁ + reach c C G M + C + G, 2 * (n + 1), by positivity, ?_⟩
  intro S _ Q _ B hB A g lip h a u hh hA hu
  obtain ⟨e2, e3⟩ := cube hh
  have hα : 0 < h ^ (1 / 3 : ℝ) := by positivity
  set α := h ^ (1 / 3 : ℝ)
  have sq : √(α ^ 2) = α := Real.sqrt_sq hα.le
  have g1 := (hg S Q B hB).1 (α ^ 2) a u (by positivity) hu
  have s1 := hs h a u hh hu
  rw [sq] at g1
  rw [e2] at s1 ⊢
  let X : Set Ω := {ω | ¬ ∀ y ∈ Icc a (a + α ^ 2), ∀ x : ℝ,
    -(C * ((y - x) ^ 2 / h)) - C * α * u ^ n ≤ k h ω x y ∧
      k h ω x y ≤ -(c * ((y - x) ^ 2 / h)) + C * α * u ^ n}
  let Y : Set S := {s | ∃ z : ℝ, G * √u * (α + |z - a| / α) < |B s z - B s a|}
  have cover : ∀ q : Ω × S, q ∉ (X ×ˢ univ) ∪ (univ ×ˢ Y) →
      Good (k h q.1) (B q.2) α a u c C G n := by
    intro q hq
    simp only [mem_union, mem_prod, mem_univ, and_true, true_and, not_or] at hq
    refine ⟨?_, fun z => ?_⟩
    · rw [← e3]
      exact not_not.1 hq.1
    · by_contra f
      exact hq.2 ⟨z, not_le.1 f⟩
  refine le_trans (measure_mono (t := (X ×ˢ univ) ∪ (univ ×ˢ Y)) ?_) ?_
  · intro q hq
    by_contra f
    refine hq fun y hy W hW hyW => ?_
    obtain ⟨x1, x2, x3⟩ := good_step (cover q f) hα hc hC hG hu lip hA (cont h hh q.1)
      (hB.continuous q.2) hy hW hyW
    have p2 : (u ^ (n + 1)) ^ 2 = u ^ (2 * (n + 1)) := by rw [← pow_mul]; ring_nf
    have p1 : u ^ (n + 1) ≤ u ^ (2 * (n + 1)) := pow_le_pow_right₀ hu (by omega)
    refine ⟨x1, x2.trans ?_, fun x hx mx => (x3 x hx mx).trans ?_⟩
    · rw [p2]
      have : D₁ ≤ D₁ + reach c C G M + C + G := by linarith
      gcongr
    · have : reach c C G M ≤ D₁ + reach c C G M + C + G := by linarith
      gcongr
  · refine (measure_union_le _ _).trans ?_
    rw [Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, mul_one, one_mul]
    refine (add_le_add s1 g1).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := Real.exp_pos (-u)
    nlinarith

/-! ### The output is continuous -/

theorem output_continuous {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℝ → Ω → ℝ → ℝ → ℝ} {V : ℝ≥0}
    (cont : ∀ h : ℝ, 0 < h → ∀ ω, Continuous (uncurry (k h ω))) (t : StepTail P k V) :
    OutputContinuous P k V := by
  intro S _ Q _ B hB A g lip h hh
  obtain ⟨D, n, hD, H⟩ := t (A * h ^ (1 / 3 : ℝ))
  set r := h ^ (2 / 3 : ℝ) with hr
  have r0 : 0 < r := by positivity
  -- on each cell, some level is good
  have cell (a : ℝ) : ∀ᵐ q : Ω × S ∂P.prod Q, ∃ ρ : ℝ, ∀ y ∈ Icc a (a + r),
      ∃ x, |x - y| ≤ ρ ∧ IsMaxOn (fun x => B q.2 x + g x + k h q.1 x y) univ x := by
    refine measure_mono_null (t := ⋂ N : ℕ, {q : Ω × S | ¬ ∀ y ∈ Icc a (a + r), ∀ W : Set ℝ,
        IsClosed W → y ∈ W → (∃ x ∈ W, IsMaxOn (fun x => B q.2 x + g x + k h q.1 x y) W x) ∧
          |windowOutput (k h q.1) W (fun x => B q.2 x + g x) y - (B q.2 y + g y)| ≤
            D * h ^ (1 / 3 : ℝ) * ((N : ℝ) + 1) ^ n ∧
          ∀ x ∈ W, IsMaxOn (fun x => B q.2 x + g x + k h q.1 x y) W x →
            |x - y| ≤ D * r * ((N : ℝ) + 1) ^ n}) ?_ ?_
    · intro q hq
      refine mem_iInter.2 fun N good => hq ⟨D * r * ((N : ℝ) + 1) ^ n, fun y hy => ?_⟩
      obtain ⟨⟨x, hx, mx⟩, -, near⟩ := good y hy univ isClosed_univ (mem_univ y)
      exact ⟨x, near x hx mx, mx⟩
    · have lim : Tendsto (fun N : ℕ => ENNReal.ofReal (D * Real.exp (-((N : ℝ) + 1)))) atTop
          (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        refine ENNReal.tendsto_ofReal ?_
        have l : Tendsto (fun N : ℕ => Real.exp (-((N : ℝ) + 1))) atTop (𝓝 0) :=
          Real.tendsto_exp_neg_atTop_nhds_zero.comp
            (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
        simpa using l.const_mul D
      refine le_antisymm (ge_of_tendsto' lim fun N => ?_) zero_le
      exact (measure_mono (iInter_subset _ N)).trans
        (H S Q B hB A g lip h a _ hh le_rfl (by linarith [N.cast_nonneg (α := ℝ)]))
  have all : ∀ᵐ q : Ω × S ∂P.prod Q, ∀ j : ℤ, ∃ ρ : ℝ, ∀ y ∈ Icc (j * (r / 2)) (j * (r / 2) + r),
      ∃ x, |x - y| ≤ ρ ∧ IsMaxOn (fun x => B q.2 x + g x + k h q.1 x y) univ x :=
    ae_all_iff.2 fun j => cell _
  filter_upwards [all] with q hq
  -- every output lies inside one of the cells
  have inside (y : ℝ) : ∃ j : ℤ, y ∈ Ioo (j * (r / 2)) (j * (r / 2) + r) := by
    refine ⟨⌈y / (r / 2)⌉ - 1, ?_, ?_⟩
    · have := (lt_div_iff₀ (by positivity : 0 < r / 2)).1 (Int.ceil_lt_add_one (y / (r / 2)) |>
        fun h => (by linarith : (⌈y / (r / 2)⌉ : ℝ) - 1 < y / (r / 2)))
      push_cast; linarith
    · have := (div_le_iff₀ (by positivity : 0 < r / 2)).1 (Int.le_ceil (y / (r / 2)))
      push_cast; linarith
  have joint : Continuous fun p : ℝ × ℝ => B q.2 p.2 + g p.2 + k h q.1 p.2 p.1 :=
    (((hB.continuous q.2).comp continuous_snd).add (lip.continuous.comp continuous_snd)).add
      ((cont h hh q.1).comp (continuous_snd.prodMk continuous_fst))
  refine ⟨fun y => ?_, continuous_iff_continuousAt.2 fun y => ?_⟩
  · obtain ⟨j, hj⟩ := inside y
    obtain ⟨ρ, hρ⟩ := hq j
    obtain ⟨x, -, mx⟩ := hρ y (Ioo_subset_Icc_self hj)
    exact ⟨_, by rintro _ ⟨z, rfl⟩; exact mx (mem_univ z)⟩
  · obtain ⟨j, hj⟩ := inside y
    obtain ⟨ρ, hρ⟩ := hq j
    set a := (j : ℝ) * (r / 2)
    have c1 := (isCompact_Icc (a := a - ρ) (b := a + r + ρ)).continuous_sSup
      (f := fun y x => B q.2 x + g x + k h q.1 x y) joint
    refine c1.continuousAt.congr ?_
    filter_upwards [isOpen_Ioo.mem_nhds hj] with y' hy'
    obtain ⟨x, hx, mx⟩ := hρ y' (Ioo_subset_Icc_self hy')
    have hx := abs_le.1 hx
    have xin : x ∈ Icc (a - ρ) (a + r + ρ) := ⟨by linarith [hy'.1], by linarith [hy'.2]⟩
    have e1 : forward (k h q.1) (fun x => B q.2 x + g x) y' = B q.2 x + g x + k h q.1 x y' :=
      le_antisymm (ciSup_le fun z => mx (mem_univ z))
        (le_ciSup (f := fun x => B q.2 x + g x + k h q.1 x y')
          ⟨_, by rintro _ ⟨z, rfl⟩; exact mx (mem_univ z)⟩ x)
    rw [e1]
    refine IsLUB.sSup_eq ⟨?_, fun m hm => hm ⟨x, xin, rfl⟩⟩
    rintro _ ⟨z, -, rfl⟩
    exact mx (mem_univ z)

/-- **U6, first part**, from the growth of Brownian motion. -/
theorem stepTail_target (gr : LineGrowth) : StepTailTarget := fun _ _ _ _ _ V _ cont strip =>
  ⟨stepTail_of_growth gr V cont strip, output_continuous cont (stepTail_of_growth gr V cont strip)⟩

end TetrominoDeposition.Goe.Drift
