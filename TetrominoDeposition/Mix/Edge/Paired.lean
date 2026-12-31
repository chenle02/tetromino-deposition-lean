/-
Le Chen. The edge, module 13: the paired martingale of the edge, with the
separation read on the scale α r of the sticky clock.
-/
module

public import TetrominoDeposition.Mix.Edge.Separated
public import TetrominoDeposition.Cell.Edge.HalfPlaneDrift

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal Nat

namespace TetrominoDeposition.Mix.Edge

open Graphical Cell Chord Cell.Edge

variable {α : unitInterval} {P : Measure Film} [IsProbabilityMeasure P]

lemma mean_eq (α : unitInterval) (r : Time) : ((fraction α * (r - 0) : ℝ≥0) : ℝ) ≤ (α:ℝ) * r := by
  simp only [tsub_zero, NNReal.coe_mul]
  exact le_rfl

/-- One unit of sticky time takes at least one unit of physical time. -/
lemma phys_ge {r : Time} (h1 : 1 ≤ (α:ℝ) * r) : 1 ≤ (r:ℝ) :=
  h1.trans (mul_le_of_le_one_left r.2 α.2.2)

/-- Every moment of the offset is at most 16 · 2^k k! r^k, for r ≥ 1. -/
theorem off_mom (hcP : MarkedClocks α P frames flags) {r : Time} (h1 : 1 ≤ (α:ℝ) * r) (c : Bool)
    (a : ℤ) (k : ℕ) :
    Integrable (fun f => |(off c r (early r f) a : ℝ)| ^ k) P ∧
      ∫ f, |(off c r (early r f) a : ℝ)| ^ k ∂P ≤ 16 * 2 ^ k * k ! * (α * r) ^ k := by
  obtain ⟨iL, kL⟩ := pois_pow (outward_law hcP (zero_le (a := r)) a false)
    (mean_eq α r) h1 k
  obtain ⟨iR, kR⟩ := pois_pow (outward_law hcP (zero_le (a := r)) a true)
    (mean_eq α r) h1 k
  have ib := (iL.add iR).const_mul (2 ^ k)
  have hm : AEStronglyMeasurable (fun f => |(off c r (early r f) a : ℝ)| ^ k) P :=
    ((continuous_abs.measurable.comp ((off_meas c r a).comp (early_meas r))).pow_const
      k).aestronglyMeasurable
  have hpt : ∀ᵐ f ∂P, |(off c r (early r f) a : ℝ)| ^ k ≤
      2 ^ k * ((outward false (frames f) (flags f) 0 r a : ℝ) ^ k +
        (outward true (frames f) (flags f) 0 r a : ℝ) ^ k) := by
    filter_upwards [film_ready hcP] with f hf
    have h := off_le hf c r a
    have n1 := Nat.cast_nonneg (α := ℝ) (outward false (frames f) (flags f) 0 r a)
    have n2 := Nat.cast_nonneg (α := ℝ) (outward true (frames f) (flags f) 0 r a)
    have h2 := abs_add_pow_le (outward false (frames f) (flags f) 0 r a : ℝ)
      (outward true (frames f) (flags f) 0 r a : ℝ) k
    rw [abs_of_nonneg (add_nonneg n1 n2), abs_of_nonneg n1, abs_of_nonneg n2] at h2
    exact (pow_le_pow_left₀ (abs_nonneg _) h k).trans h2
  have hint : Integrable (fun f => |(off c r (early r f) a : ℝ)| ^ k) P :=
    ib.mono' hm (by
      filter_upwards [hpt] with f h
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact h)
  refine ⟨hint, ?_⟩
  calc ∫ f, |(off c r (early r f) a : ℝ)| ^ k ∂P ≤
        ∫ f, 2 ^ k * ((outward false (frames f) (flags f) 0 r a : ℝ) ^ k +
          (outward true (frames f) (flags f) 0 r a : ℝ) ^ k) ∂P := integral_mono_ae hint ib hpt
    _ = 2 ^ k * ((∫ f, (outward false (frames f) (flags f) 0 r a : ℝ) ^ k ∂P) +
          ∫ f, (outward true (frames f) (flags f) 0 r a : ℝ) ^ k ∂P) := by
        rw [integral_const_mul, integral_add iL iR]
    _ ≤ 2 ^ k * (8 * k ! * (α * r) ^ k + 8 * k ! * (α * r) ^ k) := by gcongr
    _ = 16 * 2 ^ k * k ! * (α * r) ^ k := by ring

/-- Every moment of the separation step under the window law is at most 32 · 4^k k! r^k,
for r ≥ 1, uniformly in the sites and the horizon. -/
theorem dpos_mom (hcP : MarkedClocks α P frames flags) {r : Time} (h1 : 1 ≤ (α:ℝ) * r) (c : Bool)
    (a b : ℤ) (k : ℕ) :
    Integrable (fun G => |(dpos c r G a b : ℝ)| ^ k) (pastLaw P r) ∧
      ∫ G, |(dpos c r G a b : ℝ)| ^ k ∂(pastLaw P r) ≤ 32 * 4 ^ k * k ! * (α * r) ^ k := by
  have hm : Measurable fun G => |(dpos c r G a b : ℝ)| ^ k :=
    (continuous_abs.measurable.comp (dpos_meas c r a b)).pow_const k
  obtain ⟨ia, ka⟩ := off_mom hcP h1 c a k
  obtain ⟨ib, kb⟩ := off_mom hcP h1 c b k
  have ibd := (ib.add ia).const_mul (2 ^ k)
  have hpt : ∀ f, |(dpos c r (early r f) a b : ℝ)| ^ k ≤
      2 ^ k * (|(off c r (early r f) b : ℝ)| ^ k + |(off c r (early r f) a : ℝ)| ^ k) := by
    intro f
    rw [dpos_eq]
    have h := abs_add_pow_le (off c r (early r f) b : ℝ) (-(off c r (early r f) a : ℝ)) k
    rwa [← sub_eq_add_neg, abs_neg] at h
  have hint : Integrable (fun f => |(dpos c r (early r f) a b : ℝ)| ^ k) P :=
    ibd.mono' (hm.comp (early_meas r)).aestronglyMeasurable (ae_of_all _ fun f => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpt f)
  refine ⟨(integrable_map_measure hm.aestronglyMeasurable (early_meas r).aemeasurable).2 hint,
    ?_⟩
  rw [pastLaw, integral_map (early_meas r).aemeasurable hm.aestronglyMeasurable]
  calc ∫ f, |(dpos c r (early r f) a b : ℝ)| ^ k ∂P ≤
        ∫ f, 2 ^ k * (|(off c r (early r f) b : ℝ)| ^ k +
          |(off c r (early r f) a : ℝ)| ^ k) ∂P := integral_mono hint ibd hpt
    _ = 2 ^ k * ((∫ f, |(off c r (early r f) b : ℝ)| ^ k ∂P) +
          ∫ f, |(off c r (early r f) a : ℝ)| ^ k ∂P) := by
        rw [integral_const_mul, integral_add ib ia]
    _ ≤ 2 ^ k * (16 * 2 ^ k * k ! * (α * r) ^ k + 16 * 2 ^ k * k ! * (α * r) ^ k) := by gcongr
    _ = 32 * 4 ^ k * k ! * (α * r) ^ k := by
        rw [show (4 : ℝ) ^ k = 2 ^ k * 2 ^ k by rw [← mul_pow]; norm_num]; ring

/-- The separation step on the scale α r under the tie rule c. -/
def stepX (α : unitInterval) (c : Bool) (r : Time) (G : Film) (a b : ℤ) : ℝ :=
  (dpos c r G a b : ℝ) / (α * r)

lemma stepX_meas (α : unitInterval) (c : Bool) (r : Time) (a b : ℤ) :
    Measurable fun G => stepX α c r G a b :=
  (dpos_meas c r a b).div_const _

lemma prof_memLp {ε K T : ℝ} (E : Triple α P ε K T) {r : Time}
    (h1 : 1 ≤ (α:ℝ) * r) (hT : (α:ℝ) * r ≤ T) (a : ℤ) : MemLp (prof r a) 2 P := by
  have hM : 0 < Mu α K r :=
    lt_of_lt_of_le zero_lt_one (E.scale_ge h1)
  have h := memLp_of_mom hM ((prof_meas r a).sub_const _) (cprof_pow_int E.clocks E.pos r a)
    (cprof_moment E h1 hT a)
  have e : prof r a = (fun f => prof r a f - r * v0 P) +
      fun _ => (r:ℝ) * v0 P := by
    funext f
    simp
  rw [e]
  exact h.add (memLp_const _)

/-- The variance lower bound for the reward difference: from c₀ M² ≤ Var f_r(0) and |Cov(f_r(a),
f_r(b))| ≤ (c₀/2) M², E(f_r(b) − f_r(a))² ≥ c₀ M². -/
lemma diff_sq_lower {ε K T : ℝ} (E : Triple α P ε K T) {r : Time}
    (h1 : 1 ≤ (α:ℝ) * r) (hT : (α:ℝ) * r ≤ T) {c₀ : ℝ}
    (hvar : c₀ * Mu α K r ^ 2 ≤
      variance (prof r 0) P) {a b : ℤ}
    (hcov : |covariance (prof r a) (prof r b) P| ≤
      c₀ / 2 * Mu α K r ^ 2) :
    c₀ * Mu α K r ^ 2 ≤
      ∫ f, (prof r b f - prof r a f) ^ 2 ∂P := by
  have hb := prof_memLp E h1 hT b
  have ha := prof_memLp E h1 hT a
  have hv := variance_sub hb ha
  rw [prof_var E.clocks r b, prof_var E.clocks r a] at hv
  have hcomm : covariance (prof r b) (prof r a) P = covariance (prof r a) (prof r b) P :=
    covariance_comm _ _
  have hle := variance_le_expectation_sq (μ := P) (hb.sub ha).aestronglyMeasurable
  have e : P[(prof r b - prof r a) ^ 2] = ∫ f, (prof r b f - prof r a f) ^ 2 ∂P := rfl
  rw [e] at hle
  have hc := (abs_le.1 hcov).2
  linarith

lemma cprof_pow {ε K T : ℝ} (E : Triple α P ε K T) (r : Time) (a : ℤ) :
    Integrable (fun f => |prof r a f - r * v0 P| ^ pe) P :=
  cprof_pow_int E.clocks E.pos r a

/-- Moments of the reward difference: for k ≤ 80, E|f_r(b) − f_r(a)|^k ≤ 6 · 2^k M^k. -/
lemma diff_pow {ε K T : ℝ} (E : Triple α P ε K T) {r : Time}
    (h1 : 1 ≤ (α:ℝ) * r) (hT : (α:ℝ) * r ≤ T) (a b : ℤ) {k : ℕ} (hk : k ≤ pe) :
    Integrable (fun f => |prof r b f - prof r a f| ^ k) P ∧
      ∫ f, |prof r b f - prof r a f| ^ k ∂P ≤
        6 * 2 ^ k * Mu α K r ^ k := by
  have hM : 0 < Mu α K r :=
    lt_of_lt_of_le zero_lt_one (E.scale_ge h1)
  obtain ⟨ib, kb⟩ := mom_le hM ((prof_meas r b).sub_const _) (cprof_pow E r b)
    (cprof_moment E h1 hT b) hk
  obtain ⟨ia, ka⟩ := mom_le hM ((prof_meas r a).sub_const _) (cprof_pow E r a)
    (cprof_moment E h1 hT a) hk
  have hpt : ∀ f, |prof r b f - prof r a f| ^ k ≤
      2 ^ k * (|prof r b f - r * v0 P| ^ k +
        |prof r a f - r * v0 P| ^ k) := by
    intro f
    have h := abs_add_pow_le (prof r b f - r * v0 P)
      (-(prof r a f - r * v0 P)) k
    rw [abs_neg] at h
    have e : prof r b f - r * v0 P +
        -(prof r a f - r * v0 P) = prof r b f - prof r a f := by
      ring
    rwa [e] at h
  have ibd := (ib.add ia).const_mul (2 ^ k)
  have hm : Measurable fun f => |prof r b f - prof r a f| ^ k :=
    (continuous_abs.measurable.comp ((prof_meas r b).sub (prof_meas r a))).pow_const k
  have hint : Integrable (fun f => |prof r b f - prof r a f| ^ k) P :=
    ibd.mono' hm.aestronglyMeasurable (ae_of_all _ fun f => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpt f)
  refine ⟨hint, ?_⟩
  calc ∫ f, |prof r b f - prof r a f| ^ k ∂P ≤
        ∫ f, 2 ^ k * (|prof r b f - r * v0 P| ^ k +
          |prof r a f - r * v0 P| ^ k) ∂P :=
        integral_mono hint ibd hpt
    _ = 2 ^ k * ((∫ f, |prof r b f - r * v0 P| ^ k ∂P) +
          ∫ f, |prof r a f - r * v0 P| ^ k ∂P) := by
        rw [integral_const_mul, integral_add ib ia]
    _ ≤ 2 ^ k * (3 * Mu α K r ^ k +
          3 * Mu α K r ^ k) := by gcongr
    _ = _ := by ring

/-- The martingale pair at the sites a, b: both steps have mean zero, the fair coin removes the
cross term, the reward step dominates, and the third moments are at most C₃. -/
def MartAt (α : unitInterval) (P : Measure Film) (r : Time) (β M C₃ : ℝ) (a b : ℤ) : Prop :=
  (∀ c : Bool, ∫ G, stepX α c r G a b ∂(pastLaw P r) = 0) ∧
  ∫ G, stepY β M r G a b ∂(pastLaw P r) = 0 ∧
  ∑ c : Bool, ∫ G, stepX α c r G a b * stepY β M r G a b ∂(pastLaw P r) = 0 ∧
  (∀ c : Bool, ∫ G, stepX α c r G a b ^ 2 ∂(pastLaw P r) + 1 ≤
    ∫ G, stepY β M r G a b ^ 2 ∂(pastLaw P r)) ∧
  (∀ c : Bool, ∫ G, |stepX α c r G a b| ^ 3 ∂(pastLaw P r) ≤ C₃ ∧
    ∫ G, |stepY β M r G a b| ^ 3 ∂(pastLaw P r) ≤ C₃) ∧
  (∀ c : Bool, ∀ k : ℕ, k ≤ 3 →
    Integrable (fun G => |stepX α c r G a b| ^ k) (pastLaw P r) ∧
    Integrable (fun G => |stepY β M r G a b| ^ k) (pastLaw P r))

/-- **E:power-edge-mart, uniformly**: β, C₃ and the first age depend on c₀ only. -/
theorem edge_mart {c₀ : ℝ} (hc₀ : 0 < c₀) : ∃ β C₃ r₀ : ℝ, 0 < β ∧ 0 < C₃ ∧ 1 ≤ r₀ ∧
    ∀ (α : unitInterval) (P : Measure Film) [IsProbabilityMeasure P] (ε K T : ℝ),
      Triple α P ε K T → ∀ r : Time, r₀ ≤ (α:ℝ) * r → (α:ℝ) * r ≤ T →
      c₀ * Mu α K r ^ 2 ≤ variance (prof r 0) P →
      ∀ A : ℝ, 2000 ≤ A → ∀ a b : ℤ, A * (α * r) ≤ |((b - a : ℤ) : ℝ)| →
        MartAt α P r β (Mu α K r) C₃ a b := by
  obtain ⟨r₁, h₁, hr₁⟩ := sep_cov (κ := c₀ / 2) (by positivity)
  set β : ℝ := Real.sqrt (1025 / c₀) with hβdef
  have hβ : 0 < β := Real.sqrt_pos.2 (by positivity)
  have hβ2 : β ^ 2 = 1025 / c₀ := Real.sq_sqrt (by positivity)
  refine ⟨β, 12288 + 48 * β ^ 3, r₁, hβ, by positivity, h₁,
    fun α P _ ε K T E r hr hT hvar A hA a b hab => ?_⟩
  have hcP := E.clocks
  have hα := E.pos
  have h1 : 1 ≤ (α:ℝ) * r := h₁.trans hr
  have hr0 : 0 < (α:ℝ) * r := by linarith
  have hM1 := E.scale_ge h1
  have hM : 0 < Mu α K r := by linarith
  have hcov := hr₁ α P ε K T E r hr hT A hA a b hab
  have hlow := diff_sq_lower E h1 hT hvar hcov
  -- the reward step under the window law is a function of the profile at the two sites
  have eY : ∀ f, stepY β (Mu α K r) r
      (early r f) a b = β / Mu α K r *
        (prof r b f - prof r a f) := by
    intro f
    change β * (prof r b f - prof r a f) / _ = _
    ring
  have eYk : ∀ (k : ℕ) f, |stepY β (Mu α K r)
      r (early r f) a b| ^ k = (β / Mu α K r)
        ^ k * |prof r b f - prof r a f| ^ k := by
    intro k f
    rw [eY, abs_mul, abs_of_pos (div_pos hβ hM), mul_pow]
  have eXk : ∀ (k : ℕ) (c : Bool) G, |stepX α c r G a b| ^ k =
      |(dpos c r G a b : ℝ)| ^ k / ((α:ℝ) * r) ^ k := by
    intro k c G
    rw [stepX, abs_div, abs_of_pos hr0, div_pow]
  have ib := (prof_memLp E h1 hT b).integrable one_le_two
  have ia := (prof_memLp E h1 hT a).integrable one_le_two
  refine ⟨fun c => ?_, ?_, ?_, fun c => ?_, fun c => ⟨?_, ?_⟩, fun c k hk => ⟨?_, ?_⟩⟩
  · -- the separation step has mean zero (translation)
    simp only [stepX]
    rw [integral_div, dpos_mean hcP (phys_ge h1) c a b, zero_div]
  · -- the reward step has mean zero (translation)
    rw [win_integral r (stepY_meas _ _ r a b)]
    simp only [eY]
    rw [integral_const_mul, integral_sub ib ia, prof_mean hcP r b, prof_mean hcP r a, sub_self,
      mul_zero]
  · -- the cross term: the reflection pairs each tie rule with the flipped one (`cross_zero`)
    have e : ∀ c : Bool, ∫ G, stepX α c r G a b *
        stepY β (Mu α K r) r G a b
          ∂(pastLaw P r) =
        β / (α * r * Mu α K r) *
          ∫ G, (dpos c r G a b : ℝ) * (fr r G b - fr r G a) ∂(pastLaw P r) := by
      intro c
      rw [← integral_const_mul]
      congr 1
      funext G
      simp only [stepX, stepY]
      ring
    simp only [e]
    rw [← Finset.mul_sum, cross_zero hcP r a b, mul_zero]
  · -- the reward step dominates the separation step
    have hX : ∫ G, stepX α c r G a b ^ 2 ∂(pastLaw P r) ≤ 1024 := by
      have h := (dpos_mom hcP h1 c a b 2).2
      have e : (fun G => stepX α c r G a b ^ 2) =
          fun G => (dpos c r G a b : ℝ) ^ 2 / ((α:ℝ) * r) ^ 2 := by
        funext G
        rw [stepX, div_pow]
      rw [e, integral_div, div_le_iff₀ (by positivity)]
      norm_num [Nat.factorial] at h
      linarith
    have hY : 1025 ≤ ∫ G, stepY β (Mu α K r)
        r G a b ^ 2 ∂(pastLaw P r) := by
      rw [win_integral r ((stepY_meas _ _ r a b).pow_const 2)]
      simp only [eY, mul_pow]
      rw [integral_const_mul, div_pow, hβ2]
      have hM2 : 0 < Mu α K r ^ 2 := by
        positivity
      calc (1025 : ℝ) = 1025 / c₀ / Mu α K r
            ^ 2 * (c₀ * Mu α K r ^ 2) := by
            field_simp
        _ ≤ _ := by gcongr
    linarith
  · -- third moment of the separation step
    have h := (dpos_mom hcP h1 c a b 3).2
    simp only [eXk 3 c]
    rw [integral_div, div_le_iff₀ (by positivity)]
    norm_num [Nat.factorial] at h
    have : 0 ≤ 48 * β ^ 3 * ((α:ℝ) * r) ^ 3 := by positivity
    nlinarith
  · -- third moment of the reward step
    have h := (diff_pow E h1 hT a b (k := 3) (by norm_num [pe])).2
    have hm3 : Measurable fun G =>
        |stepY β (Mu α K r) r G a b| ^ 3 :=
      (continuous_abs.measurable.comp (stepY_meas _ _ r a b)).pow_const 3
    rw [win_integral r hm3]
    simp only [eYk 3]
    rw [integral_const_mul, div_pow]
    have hM3 : 0 < Mu α K r ^ 3 := by
      positivity
    calc β ^ 3 / Mu α K r ^ 3 *
          ∫ f, |prof r b f - prof r a f| ^ 3 ∂P ≤
        β ^ 3 / Mu α K r ^ 3 *
          (6 * 2 ^ 3 * Mu α K r ^ 3) := by
          gcongr
      _ = 48 * β ^ 3 := by field_simp; ring
      _ ≤ _ := by linarith
  · -- integrability of the separation step
    have h := (dpos_mom hcP h1 c a b k).1
    simp only [eXk k c]
    exact h.div_const _
  · -- integrability of the reward step
    have h := (diff_pow E h1 hT a b (k := k) (by norm_num [pe]; omega)).1
    have hmk : Measurable fun G =>
        |stepY β (Mu α K r) r G a b| ^ k :=
      (continuous_abs.measurable.comp (stepY_meas _ _ r a b)).pow_const k
    refine win_int hmk ?_
    simp only [eYk k]
    exact h.const_mul _

/-- Order is kept at a fresh window: x + Δx ≥ 0 almost surely under the window law. -/
lemma step_order (hcP : MarkedClocks α P frames flags) (c : Bool) {r : Time} (hr : 0 < (α:ℝ) * r)
    {a b : ℤ} (hab : a ≤ b) :
    ∀ᵐ G ∂(pastLaw P r), 0 ≤ ((b - a : ℤ) : ℝ) / (α * r) + stepX α c r G a b := by
  have hs : MeasurableSet {G : Film | 0 ≤ ((b - a : ℤ) : ℝ) / (α * r) + stepX α c r G a b} :=
    measurableSet_le measurable_const (measurable_const.add (stepX_meas α c r a b))
  rw [pastLaw, ae_map_iff (early_meas r).aemeasurable hs]
  filter_upwards [film_ready hcP] with f hf
  have h := order_kept hf c r hab
  simp only [stepX, dpos]
  rw [← add_div]
  apply div_nonneg _ hr.le
  push_cast
  have h' : (tsel c r (early r f) a : ℝ) ≤ tsel c r (early r f) b := by exact_mod_cast h
  linarith

end TetrominoDeposition.Mix.Edge
