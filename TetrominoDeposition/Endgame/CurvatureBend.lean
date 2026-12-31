/-
Le Chen. Second differences detect the derivative of the derivative. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.CurvatureCov
public import Mathlib.Analysis.Calculus.DerivativeTest

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame.Curvature

open Graphical Cell

def bend (f : ℝ → ℝ) (p : ℝ) := f p + f (-p) - 2*f 0

/-- If the second derivative is too small, subtract a quadratic and
apply the second derivative test at zero. -/
lemma bend_small {f : ℝ → ℝ} {R L : ℝ}
    (hi : ∀ᶠ p in 𝓝 0, DifferentiableAt ℝ f p) (hd : HasDerivAt (deriv f) R 0)
    (hR : R < L) : ∀ᶠ p : ℝ in 𝓝 0, bend f p ≤ L * p^2 := by
  let g := fun x => f x - deriv f 0 * x - L/2 * x^2
  have hdg (x : ℝ) (hx : DifferentiableAt ℝ f x) :
      HasDerivAt g (deriv f x - deriv f 0 - L*x) x := by
    have h := (hx.hasDerivAt.sub ((hasDerivAt_id' x).const_mul (deriv f 0))).sub
      (((hasDerivAt_id' x).pow 2).const_mul (L/2))
    convert h using 1
    push_cast
    ring
  have h₁ := hdg 0 hi.self_of_nhds
  have he : deriv g =ᶠ[𝓝 0] fun x => deriv f x - deriv f 0 - L*x :=
    hi.mono fun x hx => (hdg x hx).deriv
  have h₂ := ((hd.sub_const (deriv f 0)).sub
    ((hasDerivAt_id' (0 : ℝ)).const_mul L)).congr_of_eventuallyEq he
  have hmax : IsLocalMax g 0 := isLocalMax_of_deriv_deriv_neg
    (by rw [h₂.deriv]; linarith only [hR]) (by rw [h₁.deriv]; ring) h₁.continuousAt
  have h : ∀ᶠ p in 𝓝 0, g p ≤ g 0 := hmax
  have hneg : Tendsto (fun p : ℝ => -p) (𝓝 0) (𝓝 0) := by
    have ht : Tendsto (fun p : ℝ => -p) (𝓝 0) (𝓝 (-0)) :=
      (continuousAt_id (x := (0 : ℝ))).neg.tendsto
    rw [neg_zero] at ht
    exact ht
  filter_upwards [h, hneg.eventually h] with p hp hm
  dsimp [g] at hp hm
  unfold bend
  linarith only [hp, hm]

/-- For any test at step p the second difference at 2p has weights
1, 2, 1 at the three test centres. -/
lemma bend_iterate {J : ℝ → ℝ → ℝ} {p h T : ℝ} (hp : 0 < p)
    (step : ∀ x q, J x (2*q) = J (x+q) q + 2*J x q + J (x-q) q)
    (base : ∀ x, |x| ≤ h → J x p ≤ T) (n : ℕ) (x : ℝ)
    (hx : |x| + 2^n*p ≤ h) : J x (2^n*p) ≤ (2^n : ℝ)^2*T := by
  induction n generalizing x with
  | zero =>
    simp only [pow_zero, one_mul, one_pow] at hx ⊢
    exact base x (by linarith only [hx,hp])
  | succ n ih =>
    let q := 2^n*p
    have hq : 0 < q := by unfold q; positivity
    rw [pow_succ', mul_assoc] at hx
    change |x| + 2*q ≤ h at hx
    have h₁ := ih (x+q) (by change |x+q| + q ≤ h
                            linarith only [hx, abs_add_le x q, abs_of_pos hq])
    have h₂ := ih x (by change |x| + q ≤ h; linarith only [hx,hq])
    have h₃ := ih (x-q) (by change |x-q| + q ≤ h
                            linarith only [hx, abs_sub x q, abs_of_pos hq])
    rw [pow_succ', mul_assoc, step]
    dsimp only [q] at h₁ h₂ h₃
    linarith only [h₁, h₂, h₃]

lemma bend_detect {J : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {R h B A : ℝ}
    (hh : 0 < h) (hB : 0 < B) (hA : 0 < A)
    (hi : ∀ᶠ p in 𝓝 0, DifferentiableAt ℝ f p) (hd : HasDerivAt (deriv f) R 0)
    (step : ∀ x q, J x (2*q) = J (x+q) q + 2*J x q + J (x-q) q)
    (base : ∀ p, 0 < p → ∀ x, |x| ≤ h → J x p ≤ A * bend f p)
    (hb : B ≤ J 0 h) : B / (2*A*h^2) ≤ R := by
  by_contra! hn
  have ht : Tendsto (fun n : ℕ => h / (2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  obtain ⟨n,hp⟩ := (ht.eventually (bend_small hi hd hn)).exists
  let p := h / (2:ℝ)^n
  have hpos : 0 < p := by unfold p; positivity
  have he : 2^n*p = h := mul_div_cancel₀ _ (by positivity)
  have hj := bend_iterate hpos step (base p hpos) n 0 (by rw [he]; simp)
  rw [he] at hj
  have hm := (hb.trans hj).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hp hA.le) (sq_nonneg _))
  have hx : ((2:ℝ)^n)^2 * (A * (B / (2*A*h^2) * p^2)) = B/2 := by
    dsimp [p]
    field_simp
  exact (by linarith only [hB] : ¬B ≤ B/2) (hm.trans_eq hx)

end TetrominoDeposition.Endgame.Curvature
