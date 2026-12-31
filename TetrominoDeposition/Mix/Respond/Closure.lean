/-
Le Chen. L:mix-curvature (E:mix-34) with constants common to all
fractions 0 < α ≤ 1 and all variances in [lo, hi]. Book, Chapter 19.
For the second derivative of the expected height with respect to the initial slope, we follow
the draft KPZ scaling for ballistic deposition directed by James Stephens, which credits A
conditional mean test for the directed landscape, a manuscript of the
FPP-fluctuations project.
-/
module

public import TetrominoDeposition.Mix.Respond.Bridge

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Mix

open Ages (Diagram)
open Respond
open Endgame.Curvature (fourth fourth_pos Second)

universe v

lemma Respond.fourth_mono {a b : ℝ≥0} (h : a ≤ b) : fourth a ≤ fourth b := by
  unfold fourth
  linarith [Gaussian.gauss_abs_mono h 4]

/-- **L:mix-curvature.** -/
theorem responseSupply : ResponseSupply.{v} := by
  intro _ hdir hres lo hi hlo hlh
  obtain ⟨U,hU⟩ := Restrict.walkRough hi
  obtain ⟨M,J,_,hres⟩ := hres U
  obtain ⟨v₁,c₁,C₁,s₀,hv,hc₁,hC₁,hs₀,hdir⟩ := directions_at hdir
  have hlo' : (0:ℝ) < lo := by exact_mod_cast hlo
  have hhi' : (0:ℝ) < hi := by exact_mod_cast hlo.trans_le hlh
  have hf := fourth_pos hi
  let M' := fun q => max (M q) 0
  let J' := fun q => max (J q) 0
  have hM (q) : 0 ≤ M' q := le_max_right _ _
  have hJ (q) : 0 ≤ J' q := le_max_right _ _
  let H := fun m : ℝ => 2*(3*(4*(M' (2*(m+2)+2)+J' (2*(m+2)+2)) + fourth hi))
  have hH (m) : 0 < H m := by have := hM (2*(m+2)+2); have := hJ (2*(m+2)+2); positivity
  let L := leanAt v₁ c₁ C₁ (M' 1)
  have hL : 0 < L := by have := hM 1; unfold L leanAt; positivity
  refine ⟨lowConst lo hi (4*L/c₁^2) L,(2*(M' 2 + fourth hi) + H 1)/(lo:ℝ)^2,H,⌈s₀⌉₊,
    by unfold lowConst; positivity,by have := hM 2; have := hH 1; positivity,hH,
    Nat.one_le_ceil_iff.2 (by linarith),fun S _ X D h₁ h₂ ξ _ hw n A hn hA => ?_⟩
  have hns : s₀ ≤ n := Nat.ceil_le.1 hn
  have hn1 : (1:ℝ) ≤ n := hs₀.trans hns
  have hA1 : 1 ≤ A := hA.1
  have hA0 : 0 < A := by linarith
  have hD : 0 < D := hlo.trans_le h₁
  have h₁' : (lo:ℝ) ≤ D := by exact_mod_cast h₁
  have h₂' : (D:ℝ) ≤ hi := by exact_mod_cast h₂
  let E := ageAt X n A
  have hE : E.Fit X.law := fit_at X n A
  have mom (q : ℝ) (hq : 1 ≤ q) : Endgame.Moment (X.law.prod ξ) E.gain q (M' q) A := by
    obtain ⟨a,b,c⟩ := moment_at (A := A)
      (hres S X n A hn1 hA ξ (hU D h₂ ξ hw) n (by linarith) (by linarith) 0 q hq).1
    exact ⟨a,b,c.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
  have out (q : ℝ) (hq : 1 ≤ q) (r : ℕ) (hr : E.b^2 ≤ r) :
      (X.law.prod ξ).real (E.far r) ≤ J' q * ((r:ℝ)/E.b^2)^(-q) := by
    have hr' : A^2 ≤ (r:ℝ) := hr
    have hm : 1 ≤ (r:ℝ)/A^2 := (one_le_div (by positivity)).2 hr'
    have h := ((hres S X n A hn1 hA ξ (hU D h₂ ξ hw) n (by linarith) (by linarith) 0 q hq).2.1
      _ hm).1
    rw [div_mul_cancel₀ _ (by positivity : A^2 ≠ 0), ← far_at (A := A)] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have two : Second (X.law.prod ξ) E.gain (M' 2) E.b := by
    obtain ⟨a,b,c⟩ := mom 2 (by norm_num)
    simp only [Real.rpow_two, sq_abs] at b c
    exact ⟨(memLp_two_iff_integrable_sq a.aestronglyMeasurable).2 b,c⟩
  have bound (m : ℝ) (hm : 0 < m) (r : ℕ) (hr : E.b^2 ≤ r) :
      |(D:ℝ)^2 * E.response X.law ξ - E.gainCov X.law ξ r| ≤
        H m * E.b^3 * ((r:ℝ)/E.b^2)^(-m) := by
    refine (covariance_bound hD hw hE hA1 two.1 hm (hM _) (hJ _) (mom _ (by linarith))
      (out _ (by linarith)) hr).trans ?_
    have := fourth_mono h₂
    have hb : 0 < E.b := hA0
    unfold H
    gcongr
  obtain ⟨N,hN⟩ := hE.reach
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact (hN.mean_deriv hE hw hD two.1).1.mono fun h hh => tilt_at hw hh.1
  · have := hN.mean_smooth hE hw hD two.1
    rwa [lean_at hw] at this
  · rw [← response_at (A := A) hw]
    refine response_lower hw hE two.1 hA1 hlo' h₁' h₂' (by positivity) hL fun r hr => ?_
    refine competitors hw hE two.1 hA0 hv hc₁ hC₁.le (hM 1) ?_ (hdir S X n A hns hA) hr
    obtain ⟨a,b,c⟩ := mom 1 le_rfl
    simp only [Real.rpow_one] at b c
    exact ((le_abs_self _).trans abs_integral_le_integral_abs).trans c
  · rw [← response_at (A := A) hw]
    refine (response_upper hD hw hA1 (hM 2) two (hH 1) (bound 1 one_pos)).trans ?_
    have := fourth_mono h₂
    have h2 := hM 2
    have h3 := (hH 1).le
    change _ * A^3 ≤ _ * A^3
    gcongr
  · intro m hm r hr
    rw [← response_at (A := A) hw, ← cov_at (A := A)]
    exact bound m hm r hr

end TetrominoDeposition.Mix
