/-
Le Chen. Lower cost for every crossing starting in a prescribed window. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.CheapBin

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Interior

open Diameter (Data grid grid_cover)
open MeasureTheory Filter

variable {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω)

lemma cheap_window (hq : Quiet D) (K : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ t : ℝ in atTop, ∀ a : ℝ, ∀ y : ℤ,
      D.law.real (under D a t R (siteWindow y (K*D.W t))) ≤ δ := by
  obtain ⟨τ,C,t₁,hτ,hC,ht₁,hb⟩ := cheap_bin D hq
  let I := grid (K+1)
  let R := ((I.card:ℝ)*C/δ + 1)/τ
  have hsmall : I.card*(Real.exp (-τ*R)*C) ≤ δ := by
    rw [neg_mul,Real.exp_neg,mul_left_comm,← div_eq_inv_mul,div_le_iff₀ (Real.exp_pos _),
      mul_comm δ,← div_le_iff₀ hδ]
    refine le_trans ?_ (Real.add_one_le_exp _)
    unfold R
    rw [mul_div_cancel₀ _ hτ.ne']
    linarith
  refine ⟨R,by unfold R; positivity,?_⟩
  filter_upwards [eventually_ge_atTop t₁] with t ht a y
  have ht₀ := zero_lt_one.trans_le (D.physical.t₀_ge.trans (ht₁.trans ht))
  have hW : 0 < D.W t := pow_pos (D.physical.pos _ ht₀) 2
  let z (j : ℤ) := (y:ℝ)+j*D.W t
  let E (j : ℤ) := under D a t R {x | (x:ℝ) ∈ Ico (z j) (z j+D.W t)}
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le I E).trans ?_)
  · rintro ω ⟨p,hp,hx,hc⟩
    let s := (p.start:ℝ)-y
    have hi : ⌊s / D.W t⌋ ∈ I :=
      (grid_cover (B := K+1) hW (x := s) (by rw [add_sub_cancel_right]; exact hx)).1
    refine mem_iUnion₂.mpr ⟨_,hi,p,hp,?_,hc⟩
    have hl := (le_div_iff₀ hW).mp (Int.floor_le (s/D.W t))
    have hr := (div_lt_iff₀ hW).mp (Int.lt_floor_add_one (s/D.W t))
    change (p.start:ℝ) ∈ Ico (z _) (z _ + D.W t)
    dsimp only [z,s] at *
    exact ⟨by linarith only [hl],by linarith only [hr]⟩
  · exact (Finset.sum_le_sum fun j _ => hb t ht a (z j) R).trans
      (by rw [Finset.sum_const,nsmul_eq_mul]; exact hsmall)

end TetrominoDeposition.Shells.Interior
