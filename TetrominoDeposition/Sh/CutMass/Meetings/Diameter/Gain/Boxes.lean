/- Le Chen. IV.1(1). A finite grid simulates each short step for all possible endpoints.
Book, Chapters 16 and 20. -/
module

public import TetrominoDeposition.Sh.CutMass.Meetings.Diameter.Gain.Chain
public import TetrominoDeposition.Sh.CutMass.Meetings.Diameter.Gain.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical NNReal ENNReal

namespace TetrominoDeposition.Sh.Ramp.Amplify

open Graphical Shells
open Cell (AxisZ)
open Shells.Variables (Scales)
open Shells.Diameter (Region ClockLaw)
open Crossing.Confined
open Refill (cost)

universe u

open Shells.Diameter (power_width_mono)

def grid (n : ℕ) := (Finset.range (2*n)).product (Finset.Icc (-(n:ℤ)) n)

def outer (D A : ℝ) (n : ℕ) : ℝ := D + n + A + 1

variable {S : Scales} {g : ℝ → ℝ} {v s t z A H D a : ℝ} {n : ℕ} {r : ℤ} {X : AxisZ}

lemma widen (hD : 1 < D) (hA : 0 < A) (hw : 4 ≤ S.W s) (ht : S.W s ≤ S.W t)
    (hr : 0 ≤ r) (hr' : 2*(r:ℝ) ≤ S.W s) {k : ℤ} (hk : k ∈ Finset.Icc (-(n:ℤ)) n) :
    siteWindow (⌊z⌋+k*r : ℤ) (D*S.W s) ⊆ siteWindow z (outer D A n*S.W t) := by
  intro y hy
  let x := ⌊z⌋
  have he : |(x:ℝ) - z| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [show (x:ℝ) ≤ z from Int.floor_le z,
      show z < (x:ℝ)+1 from Int.lt_floor_add_one z]
  have hb : |(k:ℝ)| ≤ n := by
    exact_mod_cast (abs_le.mpr (Finset.mem_Icc.mp hk))
  have hr₀ : 0 ≤ (r:ℝ) := by exact_mod_cast hr
  have hc : |(k:ℝ)*r| ≤ (n:ℝ)*S.W t := by
    rw [abs_mul,abs_of_nonneg hr₀]
    exact mul_le_mul hb (by linarith) hr₀ (Nat.cast_nonneg _)
  change |(y:ℝ) - ((x+k*r:ℤ):ℝ)| ≤ D*S.W s at hy
  push_cast at hy
  change |(y:ℝ) - z| ≤ (D+n+A+1)*S.W t
  have hd := mul_le_mul_of_nonneg_left ht (zero_le_one.trans hD.le)
  have ha := mul_pos hA (by linarith only [hw,ht] : 0 < S.W t)
  rw [abs_le] at he hc hy ⊢
  constructor <;> linarith only [he,hc,hy,hw,ht,hd,ha]

lemma boxes (h : Division S A H n) (hs : S.Physical g) (hD : 1 < D) (hA : 0 < A)
    (ht : S.t₀ ≤ s) (he : ((2*n:ℕ):ℝ)*s = t) (hw : 4 ≤ S.W s)
    (hr : 0 ≤ r) (hr' : 2*(r:ℝ) ≤ S.W s) (hfit : A*S.W t + 1 ≤ (n:ℝ)*r)
    (hgrid : ∀ u ∈ grid n, AllPairs S v D s (a+u.1*s) (⌊z⌋+u.2*r) X) :
    Gain S v a t z A H (outer D A n) X := by
  let x := ⌊z⌋
  have hpos := h.pos
  have hm : 1 ≤ ((2*n:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ 2*n by omega)
  have hp := zero_lt_one.trans_le (hs.t₀_ge.trans ht)
  have ht' := power_width_mono hs hp ((le_mul_of_one_le_left hp.le hm).trans_eq he)
  have small (l : ℕ) (hl : l < 2*n) :
      Short X (siteWindow z (outer D A n * S.W t)) x r n s v (S.B s) (a+l*s) := by
    intro i j hi hij
    obtain ⟨k,hk,hki⟩ := centre hr hi
    have hkj : |j-(x+k*r)| ≤ 2*r := by
      simp only [abs_le] at hki hij ⊢
      omega
    have hki' : |i-(x+k*r)| ≤ 2*r := by omega
    have inside (y : ℤ) (hy : |y-(x+k*r)| ≤ 2*r) : y ∈ siteWindow (x+k*r:ℤ) (S.W s) := by
      change |(y:ℝ) - ((x+k*r:ℤ):ℝ)| ≤ S.W s
      refine le_trans ?_ hr'
      exact_mod_cast hy
    obtain ⟨p,hp',hc,hcost⟩ := hgrid (l,k)
      (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hl,hk⟩) i (inside i hki') j (inside j hkj)
    exact ⟨p,hp',fun c hz => widen hD hA hw ht' hr hr' hk (hc c hz),hcost⟩
  have inner (y : ℤ) (hy : y ∈ siteWindow z (A*S.W t)) : |y-x| ≤ (n:ℤ)*r := by
    change |(y:ℝ) - z| ≤ A*S.W t at hy
    have hu : |(y:ℝ)-x| ≤ (n:ℝ)*r := by
      rw [abs_le] at hy ⊢
      constructor <;> linarith only [hy,hfit,show (x:ℝ) ≤ z from Int.floor_le z,
        show z < (x:ℝ)+1 from Int.lt_floor_add_one z]
    exact_mod_cast hu
  intro i hi j hj
  have hi' := inner i hi
  have hj' := inner j hj
  have hd : |i-j| ≤ ((2*n:ℕ):ℤ)*r := by
    push_cast
    rw [mul_assoc]
    simp only [abs_le] at hi' hj' ⊢
    omega
  obtain ⟨p,hp',hc,hu⟩ := chain hr (by omega) small hi' hj' hd
  rw [he] at hp'
  exact ⟨p,hp',hc,hu.trans (neg_le_neg (h.saving hs ht he))⟩

end TetrominoDeposition.Sh.Ramp.Amplify
