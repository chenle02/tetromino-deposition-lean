/-
Le Chen. T:sh-order, I4b, following SQ1 Q5. Separated secants of the speed,
E:sh-scales-5. Book, Chapter 20, as in P:power-secants. The derivative levels and the length
estimate are the one-cell lemmas of Ages/SecantLevels.lean, Ages/SecantStep.lean and
Ages/SecantPowers.lean (Book, Chapter 14). Proof only; the target is
Sh/UprightScalesTarget.lean. Adapted from Sh/Secants/Gaps.lean for the upright bar (move
reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScalesTarget
public import TetrominoDeposition.Ages.SecantStep
public import TetrominoDeposition.Ages.SecantPowers

@[expose] public section
noncomputable section

set_option autoImplicit false

open Set Filter

namespace TetrominoDeposition.Sh.UprightSecants

open Graphical Ages.Diagram

/-- E:sh-scales-5 from E3 and the power bound. Put u(0) ≤ c₀ b inside the band of E3
and the cap, so the derivative at u(0) is at least c (c₀ b)^(q-1); take the derivative
levels 2^-j times that lower bound, and the Hölder estimate of E3 for the lengths. -/
theorem gaps_of_power {g : ℝ → ℝ} {a β D h₀ q c : ℝ}
    (hs : Upright.Tilts.StrictHolder g a β D) (ha : 0 < a) (hβ : 0 < β) (hD : 0 < D)
    (hh₀ : 0 < h₀) (hc : 0 < c)
    (hp : ∀ b : ℝ, |b| ≤ h₀ → c * |b| ^ q ≤ g b - g 0) : Upright.Scale.SecantGaps g := by
  obtain ⟨hcv, g', hg', hgH⟩ := hs
  set K : ℝ → ℝ := fun r => g r - g 0 with hKd
  set c₀ : ℝ := min (min (4 * a) h₀) 1 / 2 with hc₀d
  have hm0 : 0 < min (min (4 * a) h₀) 1 := lt_min (lt_min (by linarith) hh₀) one_pos
  have hc₀ : 0 < c₀ := by positivity
  have hc₀4 : c₀ ≤ 4 * a := by
    have : min (min (4 * a) h₀) 1 ≤ 4 * a := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hc₀h : c₀ ≤ h₀ := by
    have : min (min (4 * a) h₀) 1 ≤ h₀ := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hc₀1 : c₀ ≤ 1 / 2 := by have := min_le_right (min (4 * a) h₀) 1; linarith
  set A : ℝ := c * c₀ ^ (q - 1) with hAd
  have hA : 0 < A := by positivity
  obtain ⟨P, k, hP, hk, hK⟩ := secant_constant (D := D) (γ := β) hA hD hβ q
  refine ⟨P, k, hP, hk, fun b hb => ?_⟩
  set U : ℝ := c₀ * b with hUd
  have hU : 0 < U := mul_pos hc₀ hb.1
  have hUc : U ≤ c₀ := mul_le_of_le_one_right hc₀.le hb.2
  have hU1 : U ≤ 1 := by linarith
  have hUb : U ≤ b / 2 := by nlinarith [hb.1]
  have hsub : Icc 0 U ⊆ Icc (-(4 * a)) (4 * a) := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hv : ConvexOn ℝ (Icc 0 U) K := by
    refine ⟨convex_Icc 0 U, fun x hx y hy s t hs ht hst => ?_⟩
    have key := hcv.convexOn.2 (hsub hx) (hsub hy) hs ht hst
    show g (s • x + t • y) - g 0 ≤ s • (g x - g 0) + t • (g y - g 0)
    simp only [smul_eq_mul] at key ⊢
    have e : s * (g x - g 0) + t * (g y - g 0) = s * g x + t * g y - g 0 := by
      linear_combination (-(g 0)) * hst
    rw [e]; linarith
  have hder : ∀ x ∈ Icc 0 U, HasDerivAt K (g' x) x := fun x hx =>
    (hg' x (hsub hx)).sub_const (g 0)
  have hd : ∀ x ∈ Icc 0 U, DifferentiableAt ℝ K x := fun x hx => (hder x hx).differentiableAt
  have hdK : ∀ x ∈ Icc 0 U, deriv K x = g' x := fun x hx => (hder x hx).deriv
  have h0U : (0 : ℝ) ∈ Icc 0 U := ⟨le_rfl, hU.le⟩
  have hUU : U ∈ Icc 0 U := ⟨hU.le, le_rfl⟩
  have hmin : IsLocalMin K 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hh₀] with e he
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at he
    simp only [hKd, sub_self]
    exact (mul_nonneg hc.le (Real.rpow_nonneg (abs_nonneg _) _)).trans (hp e he.le)
  have hz : deriv K 0 = 0 := by
    rw [hdK 0 h0U]; exact hmin.hasDerivAt_eq_zero (hder 0 h0U)
  have hH : ∀ t ∈ Icc 0 U, ∀ s ∈ Icc 0 U, |deriv K t - deriv K s| ≤ D * |t - s| ^ β :=
    fun t ht s hs => by rw [hdK t ht, hdK s hs]; exact hgH t (hsub ht) s (hsub hs)
  -- the derivative at U is at least the slope from zero, hence at least c U^(q-1)
  have hslope := hv.slope_le_of_hasDerivAt h0U hUU hU (hder U hUU)
  rw [slope_def_field] at hslope
  have hKU : c * U ^ q ≤ K U := by
    have := hp U (by rw [abs_of_pos hU]; exact hUc.trans hc₀h)
    rwa [abs_of_pos hU] at this
  have hm : A * b ^ (q - 1) ≤ deriv K U := by
    rw [hdK U hUU]
    have hK0 : K 0 = 0 := by simp only [hKd, sub_self]
    rw [hK0, sub_zero, sub_zero] at hslope
    have e1 : A * b ^ (q - 1) = c * U ^ q / U := by
      rw [mul_div_assoc, ← Real.rpow_sub_one hU.ne', hUd, Real.mul_rpow hc₀.le hb.1.le, hAd]
      ring
    rw [e1]
    exact (div_le_div_of_nonneg_right hKU hU.le).trans hslope
  have hm0' : 0 < A * b ^ (q - 1) := mul_pos hA (Real.rpow_pos_of_pos hb.1 _)
  obtain ⟨u, d, hl⟩ := secant_levels hv hd hU hz hm0' hm
  refine ⟨u, d, fun j => ?_⟩
  obtain ⟨w, h1, h2, h3, h4, h5, e1, e2, e3, e4⟩ := hl j
  have hr := (secantLevel_mem hm0' j).1
  have hst := secant_step hv hd hH hU1 hD hβ hr h1 h2 h3 h4 h5 e1 e2 e3 e4
  have hk := hK b hb j
  dsimp only at hst hk ⊢
  refine ⟨h1, h2, h3.trans h4, h5.trans hUb, ?_⟩
  rw [show -(P * (j : ℝ)) = -P * j by ring]
  exact hk.trans hst

end TetrominoDeposition.Sh.UprightSecants
