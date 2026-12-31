/- Le Chen. J3, Chapter 20. -/
module

public import TetrominoDeposition.Sh.Swap.MassProofOne
public import TetrominoDeposition.Sh.Swap.MassProofPair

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

lemma bulk_sum {z : Ordered.Totals} {S R : ℝ} (h : Supply.Row z S R) :
    z.bulkX + z.bulkY ∈ Icc 0 S :=
  ⟨add_nonneg h.1 h.2.1,(add_le_add h.2.2.1 h.2.2.2.1).trans h.2.2.2.2.1⟩

lemma restore_rows {z w : Ordered.Totals} {n γ δ : ℝ}
    (hn : 1 ≤ n) (hg : 0 < γ) (hd : 4*γ ≤ δ)
    (hz : Supply.Row z (n^γ) (n^(-δ))) (hw : Supply.Row w (n^γ) (n^(-δ)))
    (h : (z.bulkX + z.bulkY)*(w.bulkX + w.bulkY) ≤ (n^γ)^2 →
      |z.bulkX*w.bulkY - z.bulkY*w.bulkX| ≤ 16*n^(-γ)) :
    |z.bulkX*w.bulkY - z.bulkY*w.bulkX| ≤ 18*n^(-γ) ∧
    |z.x*w.y - z.y*w.x| ≤ 18*n^(-γ) := by
  have hp := Real.rpow_nonneg (zero_le_one.trans hn) γ
  have hm := h (by
    rw [sq]
    exact mul_le_mul (bulk_sum hz).2 (bulk_sum hw).2 (bulk_sum hw).1 hp)
  refine ⟨hm.trans (mul_le_mul_of_nonneg_right (by norm_num)
    (Real.rpow_nonneg (zero_le_one.trans hn) _)),(determinant hz hw hm).trans ?_⟩
  linarith only [Ordered.loss_product hn hg hd hp le_rfl (le_refl (n^(-δ)))]

lemma estimate (ha : Supply.OneCopy.{u}) (hb : Supply.TwoCopies.{u}) (hc : Supply.Selection)
    (hcut : AnchorCutMass.{u}) (hv : AnchorVacancyLaws.{u}) {g : ℝ → ℝ}
    {B : Setting} {M : Space} {c : ℝ} (hs : Cuts.Speed.{u} g)
    (hp : B.S.Physical g) (hr : Rates.{u} B.S c B.b₀)
    (h : Range B.S c B.ρ B.ζ B.a) (hm : M.Law) (hg : B.Geometry)
    (hu : B.ShellInput M) (hcr : B.Creation M) :
    Estimate.{u} B.S B.b₀ B.ρ B.ζ B.a := by
  obtain ⟨δ,hd,ha'⟩ := ha hcut hv g B.S hs hp c B.b₀ B.ρ B.ζ B.a hr h
  obtain ⟨γ,hγ,hle,he⟩ := hc B M g hp hm hg hu hr.2.1
    ⟨h.1.1,(lt_min_iff.mp h.1.2).1⟩ h.2.1 hcr δ hd
  refine ⟨γ,hγ,?_⟩
  filter_upwards [ha' γ hγ,he,eventually_ge_atTop 1] with n hrow hsel hn
  intro Ω _ P _ N hN l r hl hr'
  let lists := fun k : Bool => if k then r else l
  let t := Trial.mk B M n lists
  have hallow : t.Allowed := by
    intro k
    cases k
    · exact hl
    · exact hr'
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have ht : 0 < t.T := zero_lt_one.trans_le (hn'.trans (hor_one hn' h.2.1.1))
  obtain ⟨hreg,em,es⟩ := hb hv t hm ht (cap_pos B.b₀ n) hallow Ω P N hN
  have kk := hsel lists hallow hreg
  change (∫ x, Ordered.mass t.weights x ∂t.law) ≤ ((n:ℝ)^γ)^2 →
    |∫ x, Ordered.signed t.weights x ∂t.law| ≤ 16 * (n:ℝ)^(-γ) at kk
  rw [em,es] at kk
  exact restore_rows hn' hγ hle (hrow Ω P N hN l hl) (hrow Ω P N hN r hr') kk

end Restore

end TetrominoDeposition.Sh.Swap
