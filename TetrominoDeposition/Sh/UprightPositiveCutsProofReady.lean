/-
Le Chen. T:sh-order, I13 R1. L:sh-i13. Polynomial range and room at real cuts. The
estimates follow Sh.PositiveCuts.Actual. The price list is translated by the actual site and
the time interval by the actual age. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightPositiveCutsProofTransfer
public import TetrominoDeposition.Sh.UprightPositiveCutsProofBulk
public import TetrominoDeposition.Sh.UprightPositiveCutsProofScales

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Classical NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.Refill.First

open Graphical (Time Counts Clocks good)
open Shells Cuts
open Shells.Variables (Scales radius)
open Exchange (Cut cuts bulk sixOptions)
open Anchor (pre post)
universe u v
variable {S : Scales} {g : ℝ → ℝ} {ρ ζ b : ℝ}

structure Ready (S : Scales) (d : Data) (o : Cut) (L r : ℝ) : Prop where
  pos : 0 < r
  width : 0 ≤ S.W r
  cap_le : 5*L ≤ S.B r
  long : r ≤ d.H
  duration : (d.H : ℝ) ≤ d.n^(6:ℝ)
  starts : ∀ J : Bool, ∀ k, |(shifted d o J k : ℝ)| ≤ d.n^(6:ℝ)

lemma prepared (hs : S.Physical g) (hb : 0 < b) (hρ : ρ ∈ Ioo 0 (1/2)) (hz : ζ ≤ 1) :
    ∀ᶠ n : ℝ in atTop, ∀ d : Data, d.n = n → Regime S ρ ζ d →
      ∀ o ∈ bulk d.n d.H ρ, ∀ j ∈ scales ρ d.n,
        Ready S d o (cap b d.n) (radius j) := by
  have ha := hs.a_pos
  filter_upwards [room hρ.1 hρ.2,allowed_sites hs,
    cap_small hs hb (show 0 < S.a/4 by positivity) (by linarith),
    eventually_ge_atTop 2,(tendsto_rpow_atTop (show 0 < (1/2:ℝ) by norm_num)).eventually_ge_atTop 16]
    with n hn hu hc hn₂ hn₁₆
  rintro d rfl hd o ho j hj
  have hm := (radius_bounds hρ.1 hρ.2 hd.1.1 hj).2.2
  have hr := hn₁₆.trans hm
  obtain ⟨ht,hc',hB,hb'⟩ := hc _ hm
  have hW : 1 ≤ S.W (radius j) := by
    change 1 ≤ (S.B (radius j))^2
    nlinarith
  have hcap : 5*cap b d.n ≤ S.B (radius j) := by
    have hpow := Real.rpow_le_one_of_one_le_of_nonpos hd.1.1
      (show -(S.a/4) ≤ 0 by linarith)
    linarith [mul_le_mul_of_nonneg_right hpow (show 0 ≤ S.B (radius j) by linarith)]
  obtain ⟨h₁,h₂⟩ := hn _ hd.1.2.1 o ho j hj
  refine ⟨by linarith,by linarith,hcap,by linarith,
    hd.1.2.2.1.trans (Real.rpow_le_rpow_of_exponent_le hd.1.1 (by norm_num)),?_⟩
  intro J k
  rw [shifted,Int.cast_sub]
  exact translated hd hz hn₂ ho (hu d rfl hd.1) J k

lemma scales_large (hρ : ρ ∈ Ioo 0 (1/2)) :
    ∀ᶠ n : ℝ in atTop, (scales ρ n).Nonempty := by
  let a := 1-ρ/2
  let b := 1-ρ/4
  have ha : 0 < a := by unfold a; linarith [hρ.2]
  have hb : a < b := by unfold a b; linarith [hρ.1]
  have hc : 0 < (b-a)/Real.log 2 := div_pos (by linarith) (Real.log_pos (by norm_num))
  filter_upwards [eventually_ge_atTop (1:ℝ),Real.tendsto_log_atTop.eventually_gt_atTop
    (1/((b-a)/Real.log 2))] with n hn h
  have ht := Variables.indices_size ha hb hn
  have hp := (div_lt_iff₀' hc).mp h
  apply Finset.card_pos.mp
  change 0 < (Variables.indices a b n).card
  exact_mod_cast (by linarith : (0:ℝ) < ((Variables.indices a b n).card : ℝ))

end TetrominoDeposition.Sh.Upright.Refill.First
