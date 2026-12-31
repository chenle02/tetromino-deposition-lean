/-
Le Chen. The edge chord, module 11 (half plane), part 2: the drift of Φ at one active state
(Book, Chapter 14).

At an active state, with z = x + iy, x = (b − a)/r ≥ A, a fresh window G of duration r and the
coin averaged out, E:power-edge-mart (`edge_mart`) and the cubic Taylor bound (`phi_taylor`)
give, by the quadratic Taylor formula,
  ½ Σ_c E Φ(z + Δ_c) ≤ Φ(z) − x/(2|z|²) + 800 C₃/|z|² ≤ Φ(z) − x/(4|z|²)
once x ≥ 3200 C₃ (`drift_abstract`, `edge_drift_step`): the linear terms have mean zero, the
cross term vanishes after the coin average (Σ_c E[Δx Δy] = 0), E(Δy)² ≥ E(Δx)² + 1 at each tie
rule, and E(|Δx| + |Δy|)³ ≤ 4(E|Δx|³ + E|Δy|³) ≤ 8 C₃. This is "choosing A large enough after
β": β and C₃ come from `edge_mart` at c₀, and A ≥ 3200 C₃ is chosen after them. The increment
stays in the closed half plane since order is kept at the cuts (`order_kept`).
-/
module

public import TetrominoDeposition.Cell.Edge.PairedMart
public import TetrominoDeposition.Cell.Edge.HalfPlaneTaylor

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace TetrominoDeposition.Cell.Edge

open Graphical Chord

/-! ### The drift for abstract increments -/

section Abstract

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma cube_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := by
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a - b))]

/-- The drift of Φ for one tie rule, before the coin average: Φ(z + Δ) is integrable, and its
mean is at most the quadratic Taylor formula plus the cubic error. -/
lemma drift_one {dx dy : Ω → ℝ} (hxm : Measurable dx) (hym : Measurable dy) {x y : ℝ}
    (hx : 0 < x) (hord : ∀ᵐ ω ∂μ, 0 ≤ x + dx ω)
    (hi : ∀ k : ℕ, k ≤ 3 → Integrable (fun ω => |dx ω| ^ k) μ ∧
      Integrable (fun ω => |dy ω| ^ k) μ) :
    Integrable (fun ω => Phi (x + dx ω) (y + dy ω)) μ ∧
      ∫ ω, Phi (x + dx ω) (y + dy ω) ∂μ ≤
        Phi x y + (Real.log ‖cz x y‖ + 1) * ∫ ω, dx ω ∂μ +
          (-Complex.arg (cz x y)) * ∫ ω, dy ω ∂μ +
          x / (2 * (x ^ 2 + y ^ 2)) * ∫ ω, dx ω ^ 2 ∂μ +
          (-(x / (2 * (x ^ 2 + y ^ 2)))) * ∫ ω, dy ω ^ 2 ∂μ +
          y / (x ^ 2 + y ^ 2) * ∫ ω, dx ω * dy ω ∂μ +
          400 / (x ^ 2 + y ^ 2) * ∫ ω, |dx ω| ^ 3 ∂μ +
          400 / (x ^ 2 + y ^ 2) * ∫ ω, |dy ω| ^ 3 ∂μ := by
  set S := x ^ 2 + y ^ 2 with hS
  have hSpos : 0 < S := by positivity
  set L := Real.log ‖cz x y‖ + 1
  set θ := Complex.arg (cz x y)
  set q1 := x / (2 * S)
  set q2 := y / S
  set q3 := 400 / S
  -- integrability of the moments
  have i1 : Integrable dx μ :=
    (hi 1 (by norm_num)).1.mono' hxm.aestronglyMeasurable
      (ae_of_all _ fun ω => by simp [Real.norm_eq_abs])
  have i2 : Integrable dy μ :=
    (hi 1 (by norm_num)).2.mono' hym.aestronglyMeasurable
      (ae_of_all _ fun ω => by simp [Real.norm_eq_abs])
  have i3 : Integrable (fun ω => dx ω ^ 2) μ :=
    (hi 2 (by norm_num)).1.congr (ae_of_all _ fun ω => sq_abs _)
  have i4 : Integrable (fun ω => dy ω ^ 2) μ :=
    (hi 2 (by norm_num)).2.congr (ae_of_all _ fun ω => sq_abs _)
  have i5 : Integrable (fun ω => dx ω * dy ω) μ :=
    (i3.add i4).mono' (hxm.mul hym).aestronglyMeasurable (ae_of_all _ fun ω => by
      simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul]
      nlinarith [sq_nonneg (|dx ω| - |dy ω|), sq_abs (dx ω), sq_abs (dy ω),
        abs_nonneg (dx ω), abs_nonneg (dy ω)])
  have i6 : Integrable (fun ω => |dx ω| ^ 3) μ := (hi 3 le_rfl).1
  have i7 : Integrable (fun ω => |dy ω| ^ 3) μ := (hi 3 le_rfl).2
  -- the partial sums of the bound
  have j1 : Integrable (fun ω => Phi x y + L * dx ω) μ :=
    (integrable_const _).add (i1.const_mul L)
  have j2 : Integrable (fun ω => Phi x y + L * dx ω + (-θ) * dy ω) μ :=
    j1.add (i2.const_mul _)
  have j3 : Integrable (fun ω => Phi x y + L * dx ω + (-θ) * dy ω + q1 * dx ω ^ 2) μ :=
    j2.add (i3.const_mul _)
  have j4 : Integrable (fun ω => Phi x y + L * dx ω + (-θ) * dy ω + q1 * dx ω ^ 2 +
      (-q1) * dy ω ^ 2) μ := j3.add (i4.const_mul _)
  have j5 : Integrable (fun ω => Phi x y + L * dx ω + (-θ) * dy ω + q1 * dx ω ^ 2 +
      (-q1) * dy ω ^ 2 + q2 * (dx ω * dy ω)) μ := j4.add (i5.const_mul _)
  have j6 : Integrable (fun ω => Phi x y + L * dx ω + (-θ) * dy ω + q1 * dx ω ^ 2 +
      (-q1) * dy ω ^ 2 + q2 * (dx ω * dy ω) + q3 * |dx ω| ^ 3) μ := j5.add (i6.const_mul _)
  have j7 : Integrable (fun ω => Phi x y + L * dx ω + (-θ) * dy ω + q1 * dx ω ^ 2 +
      (-q1) * dy ω ^ 2 + q2 * (dx ω * dy ω) + q3 * |dx ω| ^ 3 + q3 * |dy ω| ^ 3) μ :=
    j6.add (i7.const_mul _)
  -- the pointwise bound
  have hpt : ∀ᵐ ω ∂μ, Phi (x + dx ω) (y + dy ω) ≤ Phi x y + L * dx ω + (-θ) * dy ω +
      q1 * dx ω ^ 2 + (-q1) * dy ω ^ 2 + q2 * (dx ω * dy ω) + q3 * |dx ω| ^ 3 +
      q3 * |dy ω| ^ 3 := by
    filter_upwards [hord] with ω hω
    have hT := phi_taylor hx hω (dy ω) (y := y)
    have hq : (x * (dx ω ^ 2 - dy ω ^ 2) + 2 * y * dx ω * dy ω) / (2 * (x ^ 2 + y ^ 2)) =
        q1 * dx ω ^ 2 + (-q1) * dy ω ^ 2 + q2 * (dx ω * dy ω) := by
      simp only [q1, q2, hS]
      field_simp
      ring
    have hc := cube_le |dx ω| |dy ω| (abs_nonneg _) (abs_nonneg _)
    have hc' : 100 * (|dx ω| + |dy ω|) ^ 3 / (x ^ 2 + y ^ 2) ≤
        q3 * |dx ω| ^ 3 + q3 * |dy ω| ^ 3 := by
      have e : q3 * |dx ω| ^ 3 + q3 * |dy ω| ^ 3 =
          400 * (|dx ω| ^ 3 + |dy ω| ^ 3) / (x ^ 2 + y ^ 2) := by
        simp only [q3, hS]; ring
      rw [e]
      exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    rw [hq] at hT
    have := le_abs_self (Phi (x + dx ω) (y + dy ω) - Phi x y -
      ((Real.log ‖cz x y‖ + 1) * dx ω - Complex.arg (cz x y) * dy ω) -
      (q1 * dx ω ^ 2 + (-q1) * dy ω ^ 2 + q2 * (dx ω * dy ω)))
    simp only [L, θ] at *
    linarith
  -- integrability of Φ(z + Δ) from the growth bound
  have iP : Integrable (fun ω => Phi (x + dx ω) (y + dy ω)) μ := by
    have hm : Measurable fun ω => Phi (x + dx ω) (y + dy ω) := by
      have hx' : Measurable fun ω => x + dx ω := measurable_const.add hxm
      have hy' : Measurable fun ω => y + dy ω := measurable_const.add hym
      have h := phi_meas.comp (hx'.prodMk hy')
      exact h
    have ib : Integrable (fun ω => 4 * (1 + 2 * x ^ 2 + 2 * dx ω ^ 2 + 2 * y ^ 2 +
        2 * dy ω ^ 2)) μ := by
      have h := ((((integrable_const (1 + 2 * x ^ 2)).add (i3.const_mul 2)).add
        (integrable_const (2 * y ^ 2))).add (i4.const_mul 2)).const_mul 4
      refine h.congr (ae_of_all _ fun ω => ?_)
      simp only [Pi.add_apply]
    refine ib.mono' hm.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs]
    have hg := phi_growth (x + dx ω) (y + dy ω)
    nlinarith [sq_nonneg (x - dx ω), sq_nonneg (y - dy ω)]
  refine ⟨iP, ?_⟩
  have h := integral_mono_ae iP j7 hpt
  refine h.trans (le_of_eq ?_)
  rw [integral_add j6 (i7.const_mul _), integral_add j5 (i6.const_mul _),
    integral_add j4 (i5.const_mul _), integral_add j3 (i4.const_mul _),
    integral_add j2 (i3.const_mul _), integral_add j1 (i2.const_mul _),
    integral_add (integrable_const _) (i1.const_mul _), integral_const,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul]
  simp

/-- The drift of Φ at one active state, the coin averaged out: if both tie rules have mean-zero
steps, the cross term vanishes on average, E(Δy)² ≥ E(Δx)² + 1, the third moments are at most
C₃, and x ≥ 3200 C₃, then ½ Σ_c E Φ(z + Δ_c) ≤ Φ(z) − x/(4|z|²). -/
theorem drift_abstract {X : Bool → Ω → ℝ} {Y : Ω → ℝ} (hXm : ∀ c, Measurable (X c))
    (hYm : Measurable Y) {C₃ x y : ℝ} (hx : 0 < x) (hbig : 3200 * C₃ ≤ x)
    (h1 : ∀ c, ∫ ω, X c ω ∂μ = 0) (h2 : ∫ ω, Y ω ∂μ = 0)
    (h3 : ∑ c : Bool, ∫ ω, X c ω * Y ω ∂μ = 0)
    (h4 : ∀ c, ∫ ω, X c ω ^ 2 ∂μ + 1 ≤ ∫ ω, Y ω ^ 2 ∂μ)
    (h5 : ∀ c, ∫ ω, |X c ω| ^ 3 ∂μ ≤ C₃ ∧ ∫ ω, |Y ω| ^ 3 ∂μ ≤ C₃)
    (h6 : ∀ c, ∀ k : ℕ, k ≤ 3 → Integrable (fun ω => |X c ω| ^ k) μ ∧
      Integrable (fun ω => |Y ω| ^ k) μ)
    (hord : ∀ c, ∀ᵐ ω ∂μ, 0 ≤ x + X c ω) :
    (∀ c, Integrable (fun ω => Phi (x + X c ω) (y + Y ω)) μ) ∧
      (∑ c : Bool, ∫ ω, Phi (x + X c ω) (y + Y ω) ∂μ) / 2 ≤
        Phi x y - x / (4 * (x ^ 2 + y ^ 2)) := by
  have hd := fun c => drift_one (hXm c) hYm (y := y) hx (hord c) (h6 c)
  refine ⟨fun c => (hd c).1, ?_⟩
  set S := x ^ 2 + y ^ 2 with hS
  have hSpos : 0 < S := by positivity
  have hq1 : 0 < x / (2 * S) := by positivity
  have hq3 : 0 < 400 / S := by positivity
  have hb := fun c => (hd c).2
  rw [h2] at hb
  simp only [h1, mul_zero, add_zero] at hb
  rw [Fintype.sum_bool] at h3 ⊢
  have bt := hb true
  have bf := hb false
  have g4t := h4 true
  have g4f := h4 false
  have c5t := h5 true
  have c5f := h5 false
  have e1 : x / (2 * S) * ∫ ω, X true ω ^ 2 ∂μ + (-(x / (2 * S))) * ∫ ω, Y ω ^ 2 ∂μ ≤
      -(x / (2 * S)) := by nlinarith
  have e2 : x / (2 * S) * ∫ ω, X false ω ^ 2 ∂μ + (-(x / (2 * S))) * ∫ ω, Y ω ^ 2 ∂μ ≤
      -(x / (2 * S)) := by nlinarith
  have e3 : 400 / S * ∫ ω, |X true ω| ^ 3 ∂μ + 400 / S * ∫ ω, |Y ω| ^ 3 ∂μ ≤
      2 * (400 / S * C₃) := by nlinarith [c5t.1, c5t.2]
  have e4 : 400 / S * ∫ ω, |X false ω| ^ 3 ∂μ + 400 / S * ∫ ω, |Y ω| ^ 3 ∂μ ≤
      2 * (400 / S * C₃) := by nlinarith [c5f.1, c5f.2]
  have e5 : y / S * ∫ ω, X true ω * Y ω ∂μ + y / S * ∫ ω, X false ω * Y ω ∂μ = 0 := by
    rw [← mul_add, h3, mul_zero]
  have e6 : 400 / S * C₃ ≤ x / (8 * S) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hSpos (by positivity)]
    nlinarith
  have e7 : x / (4 * S) = x / (2 * S) / 2 := by field_simp; ring
  have e8 : x / (8 * S) = x / (2 * S) / 4 := by field_simp; ring
  rw [e7]
  rw [e8] at e6
  linarith

end Abstract

/-! ### The drift on the film model -/

section Film

variable {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]

/-- Order is kept at a fresh window: x + Δx ≥ 0 almost surely under the window law. -/
lemma step_order (hcρ : MarkedClocks α ρ frames flags) (c : Bool) {r : Time} (hr : 0 < (r:ℝ))
    {a b : ℤ} (hab : a ≤ b) :
    ∀ᵐ G ∂(pastLaw ρ r), 0 ≤ ((b - a : ℤ) : ℝ) / r + stepX c r G a b := by
  have hs : MeasurableSet {G : Film | 0 ≤ ((b - a : ℤ) : ℝ) / r + stepX c r G a b} :=
    measurableSet_le measurable_const (measurable_const.add (stepX_meas c r a b))
  rw [pastLaw, ae_map_iff (early_meas r).aemeasurable hs]
  filter_upwards [film_ready hcρ] with f hf
  have h := order_kept hf c r hab
  simp only [stepX, dpos]
  rw [← add_div]
  apply div_nonneg _ hr.le
  push_cast
  have h' : (tsel c r (early r f) a : ℝ) ≤ tsel c r (early r f) b := by exact_mod_cast h
  linarith

/-- E:power-edge-mart turned into the drift of Φ. The constants β, C₃, r₀ are those of `edge_mart`
at c₀ (they depend on c₀ only); the state needs x = (b − a)/r ≥ 3200 C₃, which the caller gets
by choosing A ≥ 3200 C₃ after β and C₃. -/
theorem edge_drift_step (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ)) :
    ∃ A₀ : ℝ, 10 ≤ A₀ ∧ ∀ c₀ : ℝ, 0 < c₀ → ∃ β C₃ r₀ : ℝ, 0 < β ∧ 0 < C₃ ∧
      ∀ r : Time, r₀ ≤ r → ∀ T : ℝ, (r:ℝ) ≤ T →
      c₀ * Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r ^ 2 ≤
        variance (prof r 0) ρ →
      ∀ A : ℝ, A₀ ≤ A → ∀ a b : ℤ, a ≤ b → A * r ≤ ((b - a : ℤ) : ℝ) →
      0 < ((b - a : ℤ) : ℝ) / r → 3200 * C₃ ≤ ((b - a : ℤ) : ℝ) / r → ∀ y : ℝ,
      (∀ c : Bool, Integrable (fun G => Phi (((b - a : ℤ) : ℝ) / r + stepX c r G a b)
        (y + stepY β (Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r) r G a b))
        (pastLaw ρ r)) ∧
      (∑ c : Bool, ∫ G, Phi (((b - a : ℤ) : ℝ) / r + stepX c r G a b)
        (y + stepY β (Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r) r G a b)
          ∂(pastLaw ρ r)) / 2 ≤
        Phi (((b - a : ℤ) : ℝ) / r) y - ((b - a : ℤ) : ℝ) / r /
          (4 * ((((b - a : ℤ) : ℝ) / r) ^ 2 + y ^ 2)) := by
  obtain ⟨A₀, hA₀, hm⟩ := edge_mart hcρ hα
  refine ⟨A₀, hA₀, fun c₀ hc₀ => ?_⟩
  obtain ⟨β, C₃, r₀, hβ, hC₃, h⟩ := hm c₀ hc₀
  refine ⟨β, C₃, r₀, hβ, hC₃, fun r hr T hT hvar A hA a b hab hsep hx hbig y => ?_⟩
  have hAr : A * r ≤ |((b - a : ℤ) : ℝ)| := hsep.trans (le_abs_self _)
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := h r hr T hT hvar A hA a b hAr
  have hrpos : 0 < (r:ℝ) := by
    by_contra hneg
    rw [not_lt] at hneg
    have : ((b - a : ℤ) : ℝ) / r ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by
      have : a ≤ b := hab
      exact_mod_cast sub_nonneg.mpr this) hneg
    linarith
  exact drift_abstract (fun c => stepX_meas c r a b) (stepY_meas _ _ r a b) hx hbig
    m1 m2 m3 m4 m5 m6 (fun c => step_order hcρ c hrpos hab)

end Film

end TetrominoDeposition.Cell.Edge
