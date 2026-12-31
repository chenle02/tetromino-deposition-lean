/- Le Chen. B2–B4. Choose a block before the requested failure exponent, D. -/
module

public import TetrominoDeposition.Sh.CutMass.Motion.Comparison
public import TetrominoDeposition.Exchange.WitnessScale
@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius)

universe u

namespace Gradient
open Motion

def power (C₀ J : ℝ) := J + 3*(C₀+1)

variable {S : Scales} {g : ℝ → ℝ} {C₀ c₀ C L p δ : ℝ}

/-- The power P is independent of J. The threshold may absorb J. -/
lemma window (hs : S.Physical g) (h₀ : 2 ≤ C₀) (hC : 1 ≤ C)
    (hδ : 0 < δ) :
    ∃ P : ℝ, 0 < P ∧ ∀ J : ℝ, 0 < J →
      ∀ᶠ n : ℝ in atTop, ∀ d : Data, n = d.n → d.Allowed S C₀ c₀ →
        ∃ w : ℕ, ∃ R : ℝ, 1 ≤ w ∧ S.t₀ ≤ w ∧ 0 ≤ R ∧
          1 ≤ J * Real.log n ∧ power C₀ J * Real.log n ≤ w ∧
          R + 3 + power C₀ J * Real.log n ≤ δ * ((w-1 : ℕ) : ℝ) ∧
          200*(w:ℝ) ≤ Real.log (2+n)^P ∧
          let l := scaleLog n d.T C₀ J w
          C * l^L ≤ w ∧ C * S.W w * l^p ≤ R := by
  let K := 2*C₀+4
  have hK : 0 ≤ K := by unfold K; linarith
  have hC₀ : 0 ≤ C := by linarith
  obtain ⟨A,X,hX,ht⟩ := Weights.tuned hs hδ hC₀ hK ⌈p⌉₊ ⌈L⌉₊
  refine ⟨((A+1:ℕ) : ℝ),by positivity,?_⟩
  intro J hJ
  filter_upwards [eventually_ge_atTop (3:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop X,
    Real.tendsto_log_atTop.eventually_ge_atTop (power C₀ J),
    Real.tendsto_log_atTop.eventually_ge_atTop (1/J)] with n hn hx hb hy d he hd
  subst n
  let y := Real.log d.n
  have hy' : 1 ≤ J * y := by rw [mul_comm]; exact (div_le_iff₀ hJ).mp hy
  have hy₁ : 1 ≤ y := hX.trans hx
  have hy₀ : 0 ≤ y := zero_le_one.trans hy₁
  have hj : J ≤ y := le_trans (by unfold power; linarith) hb
  have hsq : power C₀ J * y ≤ y^2 := by rw [sq]; gcongr
  obtain ⟨w,hw,ht₀,hw',hmin,hsep,hbig⟩ := ht y hx
  let R := C*(K*y^2)^⌈p⌉₊*S.W w
  have hW : 0 ≤ S.W w := sq_nonneg _
  refine ⟨w,R,hw,ht₀,by unfold R; positivity,hy',hsq.trans hw',?_,?_,?_⟩
  · rw [Nat.cast_sub hw,Nat.cast_one]
    change R + 3 + power C₀ J * y ≤ _
    change R + y^2 + 3 + δ ≤ _ at hsep
    linarith
  · rw [Real.rpow_natCast]
    exact hbig.trans (pow_le_pow_left₀ hy₀
      (Real.log_le_log (zero_lt_one.trans_le hd.1) (by linarith)) _)
  · let l := scaleLog d.n d.T C₀ J w
    have hl := log_window hd h₀ hn hy' (hs.t₀_ge.trans ht₀)
    have hx' : l ≤ K*y^2 := by
      refine hl.2.trans ?_
      change (J+2*C₀+3)*y ≤ K*y^2
      have h : J+2*C₀+3 ≤ K*y := by unfold K; nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h hy₀]
    have bound (q : ℝ) : l^q ≤ (K*y^2)^⌈q⌉₊ := by
      refine (Real.rpow_le_rpow_of_exponent_le hl.1 (Nat.le_ceil q)).trans ?_
      rw [Real.rpow_natCast]
      exact pow_le_pow_left₀ (zero_le_one.trans hl.1) hx' _
    refine ⟨(mul_le_mul_of_nonneg_left (bound L) hC₀).trans hmin,?_⟩
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (bound p) hC₀) hW

end Gradient

end TetrominoDeposition.Sh.Cuts.Parts
