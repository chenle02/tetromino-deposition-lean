/- Le Chen. J3, Chapter 20. -/
module

public import TetrominoDeposition.Sh.Swap.MassProofData
public import TetrominoDeposition.Ordered.Parameters
public import TetrominoDeposition.Ordered.Products

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Swap

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius side)

universe u

namespace Restore

/-- The exponents read by M1. -/
lemma special_range {S : Scales} {g : ℝ → ℝ} (hs : S.Physical g)
    {c : ℝ} (hc : 0 < c) :
    let ρ := min (1/4) (c/3)
    Range S c ρ ρ (Cuts.eta S * ρ / 16) := by
  obtain ⟨_,hr,_,hr',ha,he,_⟩ :=
    Ordered.weight_parameters S.a S.b c hs.a_pos (by linarith [hs.b_lt]) hc
  exact ⟨⟨hr,hr'⟩,⟨hr,le_rfl⟩,ha,he.le⟩

/-- Change one product. The same estimate with the rows reversed
controls the opposite sign. -/
lemma change_product {x y u v S R : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hx : u ≤ x) (hy : v ≤ y)
    (hl : x ≤ S) (hr : y ≤ S) (ha : x-u ≤ R) (hb : y-v ≤ R) :
    x*y - u*v ∈ Icc 0 (2*R*S) := by
  have h₁ := mul_le_mul ha hr (hv.trans hy) ((sub_nonneg.mpr hx).trans ha)
  have h₂ := mul_le_mul hb (hx.trans hl) hu ((sub_nonneg.mpr hy).trans hb)
  exact ⟨sub_nonneg.mpr (mul_le_mul hx hy hv (hu.trans hx)),by linarith⟩

lemma determinant {z w : Ordered.Totals} {S R B : ℝ}
    (hz : 0 ≤ z.bulkX ∧ 0 ≤ z.bulkY ∧ z.bulkX ≤ z.x ∧ z.bulkY ≤ z.y ∧
      z.x + z.y ≤ S ∧ z.x - z.bulkX + (z.y - z.bulkY) ≤ R)
    (hw : 0 ≤ w.bulkX ∧ 0 ≤ w.bulkY ∧ w.bulkX ≤ w.x ∧ w.bulkY ≤ w.y ∧
      w.x + w.y ≤ S ∧ w.x - w.bulkX + (w.y - w.bulkY) ≤ R)
    (h : |z.bulkX*w.bulkY - z.bulkY*w.bulkX| ≤ B) :
    |z.x*w.y - z.y*w.x| ≤ B + 2*R*S := by
  obtain ⟨zx,zy,za,zb,zc,zd⟩ := hz
  obtain ⟨wx,wy,wa,wb,wc,wd⟩ := hw
  obtain ⟨p,q⟩ := change_product (S := S) (R := R) zx wy za wb
    (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨r,s⟩ := change_product (S := S) (R := R) zy wx zb wa
    (by linarith) (by linarith) (by linarith) (by linarith)
  rw [abs_le] at h ⊢
  constructor <;> linarith

/-- Absorb a finite collection of polynomial losses by shrinking
the smallest exponent once. -/
lemma absorb_four {δ : ℝ} (hd : 0 < δ) (A B C D : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      A * (n:ℝ) ^ (-(1:ℝ)) + B * (n:ℝ) ^ (-δ) + C * (n:ℝ) ^ (-(1:ℝ)) +
        D * (n:ℝ) ^ (-(1:ℝ)) ≤ (n:ℝ) ^ (-min 1 δ / 2) := by
  have h := lt_min (by norm_num : (0:ℝ) < 1) hd
  have hu : -(1:ℝ) < -min 1 δ / 2 := by linarith [min_le_left 1 δ]
  have hv : -δ < -min 1 δ / 2 := by linarith [min_le_right 1 δ]
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hn.eventually (Ordered.absorb_power (4*A) hu),
    hn.eventually (Ordered.absorb_power (4*B) hv),
    hn.eventually (Ordered.absorb_power (4*C) hu),
    hn.eventually (Ordered.absorb_power (4*D) hu)] with x h₁ h₂ h₃ h₄
  linarith

end Restore

end TetrominoDeposition.Sh.Swap
