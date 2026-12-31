/-
Le Chen. The edge chord, module 10 (paired flat winners), part 9: the martingale pair
E:power-edge-mart (Book, Chapter 14). One step of the two paths from the outputs a < b, before
stopping (separation at least A r), over a fresh window of duration r with law `pastLaw ρ r`
and a fresh fair coin c. The normalized separation step is Δx = Δ / r with Δ = (Z_b − b) −
(Z_a − a), and the reward step is Δy = β (f_r(b) − f_r(a)) / M_r, flat rewards right minus
left. Then E[Δx Δy] = 0 (fair coin), E[(Δy)²] ≥ E[(Δx)²] + 1, and the third absolute moments
are bounded by a constant. In the chain (PairedChain) the conditional expectation E_j is this
expectation at the current outputs (`chain_step`).
-/
module

public import TetrominoDeposition.Cell.Edge.PairedMoments
public import TetrominoDeposition.Cell.Edge.Separated

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Nat

namespace TetrominoDeposition.Cell.Edge

open Graphical Chord

/-! ### The two steps -/

/-- The normalized separation step Δx = ((Z_b − b) − (Z_a − a)) / r under the tie rule c. -/
def stepX (c : Bool) (r : Time) (G : Film) (a b : ℤ) : ℝ := (dpos c r G a b : ℝ) / r

/-- The reward step Δy = β (f_r(b) − f_r(a)) / M, flat rewards right minus left. -/
def stepY (β M : ℝ) (r : Time) (G : Film) (a b : ℤ) : ℝ := β * (fr r G b - fr r G a) / M

lemma stepX_meas (c : Bool) (r : Time) (a b : ℤ) : Measurable fun G => stepX c r G a b :=
  (dpos_meas c r a b).div_const _

lemma stepY_meas (β M : ℝ) (r : Time) (a b : ℤ) : Measurable fun G => stepY β M r G a b :=
  (((fr_meas r b).sub (fr_meas r a)).const_mul β).div_const M

/-! ### The profile at two sites -/

section Profile

variable {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]

omit [IsProbabilityMeasure ρ] in
lemma Mr_ge_one {T : ℝ} {r : Time} (h1 : 1 ≤ (r:ℝ)) :
    1 ≤ Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r := by
  have hk : 1 ≤ Kh ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T := le_max_left _ _
  have hp : 1 ≤ (r:ℝ) ^ ae := Real.one_le_rpow h1 (by norm_num [ae])
  calc (1:ℝ) = 1 * 1 := by ring
    _ ≤ _ := mul_le_mul hk hp zero_le_one (by linarith)

omit [IsProbabilityMeasure ρ] in
lemma win_int {r : Time} {F : Film → ℝ} (hF : Measurable F)
    (h : Integrable (fun f => F (early r f)) ρ) : Integrable F (pastLaw ρ r) :=
  (integrable_map_measure hF.aestronglyMeasurable (early_meas r).aemeasurable).2 h

lemma prof_memLp (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ)) {T : ℝ} {r : Time}
    (h1 : 1 ≤ (r:ℝ)) (hT : (r:ℝ) ≤ T) (a : ℤ) : MemLp (prof r a) 2 ρ := by
  have hM : 0 < Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r :=
    lt_of_lt_of_le zero_lt_one (Mr_ge_one h1)
  have h := memLp_of_mom hM ((prof_meas r a).sub_const _) (cprof_pow_int hcρ hα r a)
    (cprof_moment hcρ hα h1 hT a)
  have e : prof r a = (fun f => prof r a f - r * velocity ρ frames (marks ∘ flags) 0) +
      fun _ => (r:ℝ) * velocity ρ frames (marks ∘ flags) 0 := by
    funext f
    simp
  rw [e]
  exact h.add (memLp_const _)

/-- The variance of the profile is the same at every site (translation). -/
lemma prof_var (hcρ : MarkedClocks α ρ frames flags) (r : Time) (a : ℤ) :
    variance (prof r a) ρ = variance (prof r 0) ρ := by
  rw [variance_eq_integral (prof_meas r a).aemeasurable,
    variance_eq_integral (prof_meas r 0).aemeasurable, prof_mean hcρ r a]
  have hΦ : Measurable fun g : ℤ → ℝ => (g 0 - ∫ f, prof r 0 f ∂ρ) ^ 2 := by fun_prop
  have hs := prof_shift hcρ r a hΦ
  simpa only [zero_add] using hs

/-- The variance lower bound for the reward difference: from c₀ M² ≤ Var f_r(0) and |Cov(f_r(a),
f_r(b))| ≤ (c₀/2) M², E(f_r(b) − f_r(a))² ≥ c₀ M². -/
lemma diff_sq_lower (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ)) {T : ℝ} {r : Time}
    (h1 : 1 ≤ (r:ℝ)) (hT : (r:ℝ) ≤ T) {c₀ : ℝ}
    (hvar : c₀ * Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r ^ 2 ≤
      variance (prof r 0) ρ) {a b : ℤ}
    (hcov : |covariance (prof r a) (prof r b) ρ| ≤
      c₀ / 2 * Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r ^ 2) :
    c₀ * Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r ^ 2 ≤
      ∫ f, (prof r b f - prof r a f) ^ 2 ∂ρ := by
  have hb := prof_memLp hcρ hα h1 hT b
  have ha := prof_memLp hcρ hα h1 hT a
  have hv := variance_sub hb ha
  rw [prof_var hcρ r b, prof_var hcρ r a] at hv
  have hcomm : covariance (prof r b) (prof r a) ρ = covariance (prof r a) (prof r b) ρ :=
    covariance_comm _ _
  have hle := variance_le_expectation_sq (μ := ρ) (hb.sub ha).aestronglyMeasurable
  have e : ρ[(prof r b - prof r a) ^ 2] = ∫ f, (prof r b f - prof r a f) ^ 2 ∂ρ := rfl
  rw [e] at hle
  have hc := (abs_le.1 hcov).2
  linarith

/-- Moments of the reward difference: for k ≤ 80, E|f_r(b) − f_r(a)|^k ≤ 6 · 2^k M^k. -/
lemma diff_pow (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ)) {T : ℝ} {r : Time}
    (h1 : 1 ≤ (r:ℝ)) (hT : (r:ℝ) ≤ T) (a b : ℤ) {k : ℕ} (hk : k ≤ pe) :
    Integrable (fun f => |prof r b f - prof r a f| ^ k) ρ ∧
      ∫ f, |prof r b f - prof r a f| ^ k ∂ρ ≤
        6 * 2 ^ k * Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r ^ k := by
  have hM : 0 < Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r :=
    lt_of_lt_of_le zero_lt_one (Mr_ge_one h1)
  obtain ⟨ib, kb⟩ := mom_le hM ((prof_meas r b).sub_const _) (cprof_pow_int hcρ hα r b)
    (cprof_moment hcρ hα h1 hT b) hk
  obtain ⟨ia, ka⟩ := mom_le hM ((prof_meas r a).sub_const _) (cprof_pow_int hcρ hα r a)
    (cprof_moment hcρ hα h1 hT a) hk
  have hpt : ∀ f, |prof r b f - prof r a f| ^ k ≤
      2 ^ k * (|prof r b f - r * velocity ρ frames (marks ∘ flags) 0| ^ k +
        |prof r a f - r * velocity ρ frames (marks ∘ flags) 0| ^ k) := by
    intro f
    have h := abs_add_pow_le (prof r b f - r * velocity ρ frames (marks ∘ flags) 0)
      (-(prof r a f - r * velocity ρ frames (marks ∘ flags) 0)) k
    rw [abs_neg] at h
    have e : prof r b f - r * velocity ρ frames (marks ∘ flags) 0 +
        -(prof r a f - r * velocity ρ frames (marks ∘ flags) 0) = prof r b f - prof r a f := by
      ring
    rwa [e] at h
  have ibd := (ib.add ia).const_mul (2 ^ k)
  have hm : Measurable fun f => |prof r b f - prof r a f| ^ k :=
    (continuous_abs.measurable.comp ((prof_meas r b).sub (prof_meas r a))).pow_const k
  have hint : Integrable (fun f => |prof r b f - prof r a f| ^ k) ρ :=
    ibd.mono' hm.aestronglyMeasurable (ae_of_all _ fun f => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpt f)
  refine ⟨hint, ?_⟩
  calc ∫ f, |prof r b f - prof r a f| ^ k ∂ρ ≤
        ∫ f, 2 ^ k * (|prof r b f - r * velocity ρ frames (marks ∘ flags) 0| ^ k +
          |prof r a f - r * velocity ρ frames (marks ∘ flags) 0| ^ k) ∂ρ :=
        integral_mono hint ibd hpt
    _ = 2 ^ k * ((∫ f, |prof r b f - r * velocity ρ frames (marks ∘ flags) 0| ^ k ∂ρ) +
          ∫ f, |prof r a f - r * velocity ρ frames (marks ∘ flags) 0| ^ k ∂ρ) := by
        rw [integral_const_mul, integral_add ib ia]
    _ ≤ 2 ^ k * (3 * Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r ^ k +
          3 * Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r ^ k) := by gcongr
    _ = _ := by ring

end Profile

/-! ### The martingale pair -/

section Mart

variable {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]

/-- E:power-edge-mart (book Chapter 14), one step before stopping, at outputs a, b with |b − a| ≥
A r, over a fresh window (law `pastLaw ρ r`) and a fresh fair coin c. Both steps have mean
zero; the cross term vanishes for the fair coin (∑ over c); the reward step dominates: E(Δy)²
≥ E(Δx)² + 1 at each tie rule; third absolute moments are at most C₃. The variance lower
constant comes from c₀ (the contradiction hypothesis c₀ M_r² ≤ Var f_r(0)) and `sep_cov`
with ε = c₀/2: E(f_r(b) − f_r(a))² ≥ 2c₀M_r² − c₀M_r² = c₀M_r²; then β² = 1025/c₀ beats E(Δx)²
≤ 1024 (`dpos_mom`, k = 2). β, C₃ and r₀ depend on c₀ (and the law) only, not on T or on A ≥
A₀; A₀ is that of `sep_cov`. -/
theorem edge_mart (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ)) :
    ∃ A₀ : ℝ, 10 ≤ A₀ ∧ ∀ c₀ : ℝ, 0 < c₀ → ∃ β C₃ r₀ : ℝ, 0 < β ∧ 0 < C₃ ∧
      ∀ r : Time, r₀ ≤ r → ∀ T : ℝ, (r:ℝ) ≤ T →
      c₀ * Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r ^ 2 ≤
        variance (prof r 0) ρ →
      ∀ A : ℝ, A₀ ≤ A → ∀ a b : ℤ, A * r ≤ |((b - a : ℤ) : ℝ)| →
      (∀ c : Bool, ∫ G, stepX c r G a b ∂(pastLaw ρ r) = 0) ∧
      ∫ G, stepY β (Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r) r G a b
        ∂(pastLaw ρ r) = 0 ∧
      ∑ c : Bool, ∫ G, stepX c r G a b *
        stepY β (Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r) r G a b
          ∂(pastLaw ρ r) = 0 ∧
      (∀ c : Bool, ∫ G, stepX c r G a b ^ 2 ∂(pastLaw ρ r) + 1 ≤
        ∫ G, stepY β (Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r) r G a b ^ 2
          ∂(pastLaw ρ r)) ∧
      (∀ c : Bool, ∫ G, |stepX c r G a b| ^ 3 ∂(pastLaw ρ r) ≤ C₃ ∧
        ∫ G, |stepY β (Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r) r G a b| ^ 3
          ∂(pastLaw ρ r) ≤ C₃) ∧
      (∀ c : Bool, ∀ k : ℕ, k ≤ 3 →
        Integrable (fun G => |stepX c r G a b| ^ k) (pastLaw ρ r) ∧
        Integrable (fun G =>
          |stepY β (Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r) r G a b| ^ k)
          (pastLaw ρ r)) := by
  obtain ⟨A₀, hA₀, hsep⟩ := sep_cov hcρ hα
  refine ⟨A₀, hA₀, fun c₀ hc₀ => ?_⟩
  obtain ⟨r₁, hr₁⟩ := hsep (c₀ / 2) (by positivity)
  set β : ℝ := Real.sqrt (1025 / c₀) with hβdef
  have hβ : 0 < β := Real.sqrt_pos.2 (by positivity)
  have hβ2 : β ^ 2 = 1025 / c₀ := Real.sq_sqrt (by positivity)
  refine ⟨β, 12288 + 48 * β ^ 3, max 1 r₁, hβ, by positivity,
    fun r hr T hT hvar A hA a b hab => ?_⟩
  have h1 : 1 ≤ (r:ℝ) := le_trans (le_max_left _ _) hr
  have hr0 : 0 < (r:ℝ) := by linarith
  have hM1 := Mr_ge_one (ρ := ρ) (T := T) h1
  have hM : 0 < Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r := by linarith
  have hcov := hr₁ r (le_trans (le_max_right _ _) hr) T hT A hA a b hab
  have hlow := diff_sq_lower hcρ hα h1 hT hvar hcov
  -- the reward step under the window law is a function of the profile at the two sites
  have eY : ∀ f, stepY β (Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r) r
      (early r f) a b = β / Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r *
        (prof r b f - prof r a f) := by
    intro f
    change β * (prof r b f - prof r a f) / _ = _
    ring
  have eYk : ∀ (k : ℕ) f, |stepY β (Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r)
      r (early r f) a b| ^ k = (β / Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r)
        ^ k * |prof r b f - prof r a f| ^ k := by
    intro k f
    rw [eY, abs_mul, abs_of_pos (div_pos hβ hM), mul_pow]
  have eXk : ∀ (k : ℕ) (c : Bool) G, |stepX c r G a b| ^ k =
      |(dpos c r G a b : ℝ)| ^ k / (r:ℝ) ^ k := by
    intro k c G
    rw [stepX, abs_div, abs_of_pos hr0, div_pow]
  have ib := (prof_memLp hcρ hα h1 hT b).integrable one_le_two
  have ia := (prof_memLp hcρ hα h1 hT a).integrable one_le_two
  refine ⟨fun c => ?_, ?_, ?_, fun c => ?_, fun c => ⟨?_, ?_⟩, fun c k hk => ⟨?_, ?_⟩⟩
  · -- the separation step has mean zero (translation)
    simp only [stepX]
    rw [integral_div, dpos_mean hcρ h1 c a b, zero_div]
  · -- the reward step has mean zero (translation)
    rw [win_integral r (stepY_meas _ _ r a b)]
    simp only [eY]
    rw [integral_const_mul, integral_sub ib ia, prof_mean hcρ r b, prof_mean hcρ r a, sub_self,
      mul_zero]
  · -- the cross term: the reflection pairs each tie rule with the flipped one (`cross_zero`)
    have e : ∀ c : Bool, ∫ G, stepX c r G a b *
        stepY β (Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r) r G a b
          ∂(pastLaw ρ r) =
        β / (r * Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r) *
          ∫ G, (dpos c r G a b : ℝ) * (fr r G b - fr r G a) ∂(pastLaw ρ r) := by
      intro c
      rw [← integral_const_mul]
      congr 1
      funext G
      simp only [stepX, stepY]
      ring
    simp only [e]
    rw [← Finset.mul_sum, cross_zero hcρ r a b, mul_zero]
  · -- the reward step dominates the separation step
    have hX : ∫ G, stepX c r G a b ^ 2 ∂(pastLaw ρ r) ≤ 1024 := by
      have h := (dpos_mom hcρ h1 c a b 2).2
      have e : (fun G => stepX c r G a b ^ 2) =
          fun G => (dpos c r G a b : ℝ) ^ 2 / (r:ℝ) ^ 2 := by
        funext G
        rw [stepX, div_pow]
      rw [e, integral_div, div_le_iff₀ (by positivity)]
      norm_num [Nat.factorial] at h
      linarith
    have hY : 1025 ≤ ∫ G, stepY β (Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r)
        r G a b ^ 2 ∂(pastLaw ρ r) := by
      rw [win_integral r ((stepY_meas _ _ r a b).pow_const 2)]
      simp only [eY, mul_pow]
      rw [integral_const_mul, div_pow, hβ2]
      have hM2 : 0 < Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r ^ 2 := by
        positivity
      calc (1025 : ℝ) = 1025 / c₀ / Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r
            ^ 2 * (c₀ * Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r ^ 2) := by
            field_simp
        _ ≤ _ := by gcongr
    linarith
  · -- third moment of the separation step
    have h := (dpos_mom hcρ h1 c a b 3).2
    simp only [eXk 3 c]
    rw [integral_div, div_le_iff₀ (by positivity)]
    norm_num [Nat.factorial] at h
    have : 0 ≤ 48 * β ^ 3 * (r:ℝ) ^ 3 := by positivity
    nlinarith
  · -- third moment of the reward step
    have h := (diff_pow hcρ hα h1 hT a b (k := 3) (by norm_num [pe])).2
    have hm3 : Measurable fun G =>
        |stepY β (Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r) r G a b| ^ 3 :=
      (continuous_abs.measurable.comp (stepY_meas _ _ r a b)).pow_const 3
    rw [win_integral r hm3]
    simp only [eYk 3]
    rw [integral_const_mul, div_pow]
    have hM3 : 0 < Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r ^ 3 := by
      positivity
    calc β ^ 3 / Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r ^ 3 *
          ∫ f, |prof r b f - prof r a f| ^ 3 ∂ρ ≤
        β ^ 3 / Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r ^ 3 *
          (6 * 2 ^ 3 * Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r ^ 3) := by
          gcongr
      _ = 48 * β ^ 3 := by field_simp; ring
      _ ≤ _ := by linarith
  · -- integrability of the separation step
    have h := (dpos_mom hcρ h1 c a b k).1
    simp only [eXk k c]
    exact h.div_const _
  · -- integrability of the reward step
    have h := (diff_pow hcρ hα h1 hT a b (k := k) (by norm_num [pe]; omega)).1
    have hmk : Measurable fun G =>
        |stepY β (Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r) r G a b| ^ k :=
      (continuous_abs.measurable.comp (stepY_meas _ _ r a b)).pow_const k
    refine win_int hmk ?_
    simp only [eYk k]
    exact h.const_mul _

end Mart

end TetrominoDeposition.Cell.Edge
