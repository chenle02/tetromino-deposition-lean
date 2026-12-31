/-
Le Chen. T:sh-order, I13 R4. L:sh-i13. The interior rectangle and the two closed
cylinders. Local step from Exchange.OptionsDecent. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofHalf
public import TetrominoDeposition.Sh.UprightRefillProofSeparated

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function ProbabilityTheory
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill

open Graphical (Counts good regular ring Clocks Time)
open Shells Anchor Exchange Cuts CuttingPlanarity
open Shells.Variables (Scales radius)
universe u v

open Cell (AxisZ)

variable {S : Scales} {g : ℝ → ℝ} {D : ℝ} {i j : ℕ} {a b : Index} {d : Data}

lemma renew_local {μ : Measure AxisZ} {G : Count.Centre → Set AxisZ} {X Y : AxisZ}
    (hS : S.Physical g) (hD : 30 ≤ D) (hj : S.t₀ ≤ radius j)
    (h : Count.Tests μ (6*radius j) (S.W (6*radius j)) (1/10) G)
    (hXY : Safe X Y) (hY : Y ∈ G (countCentre S (radius j) a)) :
    renew (cylinders S D) j a X Y ∈ G (countCentre S (radius j) a) := by
  have hr : 0 < radius j := zero_lt_one.trans_le (hS.t₀_ge.trans hj)
  have hW : 0 < S.W (radius j) := pow_pos (hS.pos _ hr) 2
  have hW6 : S.W (6*radius j) ≤ 6*S.W (radius j) := by
    have := Exchange.width_ratio hS hj (show radius j ≤ 6*radius j by linarith)
    rwa [mul_div_cancel_right₀ _ hr.ne'] at this
  have hl : (cylinders S D).lo j a ≤ (cylinders S D).hi j a := by
    change gridTime (radius j) a - 6*radius j ≤ gridTime (radius j) a + 6*radius j
    linarith
  refine (iff_of_eq ((h _).2.1 _ _ (fill_safe _ _ _ hXY) hXY.right ?_)).mpr hY
  intro t ht z hz
  rw [fill_launch hl _ hXY,ite_eq_left]
  obtain ⟨t₁,t₂⟩ := ht
  change gridTime (radius j) a - 3*radius j ≤ t at t₁
  change t ≤ gridTime (radius j) a - 3*radius j + 6*radius j at t₂
  change |(z.1:ℝ) - gridSite S (radius j) a| ≤ 4*S.W (6*radius j) at hz
  refine ⟨inSpan_of ⟨?_,?_⟩,?_⟩
  · change gridTime (radius j) a - 6*radius j < t
    linarith
  · change t < gridTime (radius j) a + 6*radius j
    linarith
  · change |(z.1:ℝ) - gridSite S (radius j) a| ≤ D*S.W (radius j)
    nlinarith

lemma nested_in (hS : S.Physical g) (hD : 30 ≤ D)
    (h : ∀ t x, (crate S d D i b).inside 0 t x → (crate S d D j a).inside 0 t x) :
    (cylinders S D).In i b j a := by
  let R := crate S d D i b
  let Q := crate S d D j a
  have hr : 0 < R.r := Variables.radius_pos i
  have hw : 0 < R.W := pow_pos (hS.pos _ hr) 2
  have hc : |(R.b.2:ℝ) - R.b.2| ≤ R.D*R.W + 0 := by
    rw [sub_self,abs_zero,add_zero]
    exact mul_nonneg (show 0 ≤ D by linarith) hw.le
  refine ⟨?_,?_,?_⟩
  · have kl := (abs_le.mp (h (R.b.1-6*R.r) R.b.2
      ⟨abs_le.mpr ⟨by linarith,by linarith⟩,hc⟩).1).1
    change Q.b.1-6*Q.r ≤ R.b.1-6*R.r
    change -(6*Q.r) ≤ R.b.1-6*R.r-Q.b.1 at kl
    linarith
  · have ku := (abs_le.mp (h (R.b.1+6*R.r) R.b.2
      ⟨abs_le.mpr ⟨by linarith,by linarith⟩,hc⟩).1).2
    change R.b.1+6*R.r ≤ Q.b.1+6*Q.r
    change R.b.1+6*R.r-Q.b.1 ≤ 6*Q.r at ku
    linarith
  · intro x hx
    change |(x:ℝ)-R.b.2| ≤ R.D*R.W at hx
    have hz := (h R.b.1 x ⟨abs_le.mpr ⟨by linarith,by linarith⟩,by rw [add_zero]; exact hx⟩).2
    rw [add_zero] at hz
    exact hz

end TetrominoDeposition.Sh.Upright.Refill
