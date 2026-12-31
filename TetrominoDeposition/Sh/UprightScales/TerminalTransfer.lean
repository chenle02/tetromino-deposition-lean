/-
Le Chen. T:sh-order, I4a, following SQ1 Q4d. Return from the auxiliary scale to the
original envelope. Book, Chapter 20. Adapted from Sh/Scales/TerminalTransfer.lean for the
upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.TerminalScale

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightScales.Mult

open Graphical Cell

universe u

variable {v b l d K M C c A : ℝ} {T τ : Time}

/-- Increase the prefactor to pay for thresholds below the multiplier. -/
lemma rescale (h : Tails.{u} v T (K*b) l C c) (hk : 1 ≤ K) (hm : K ≤ M)
    (hc : 0 < c) (hC : C ≤ A) (ha : Real.exp c ≤ A)
    (hl : d ≤ l) (hw : b / d ≤ K*b / l) :
    Tails.{u} v T b d A (c / M) := by
  intro Ω _ P _ N H z hz
  have hK := zero_lt_one.trans_le hk
  have hM := hK.trans_le hm
  have hA := (Real.exp_pos _).trans_le ha
  by_cases he : z ≤ M
  · have hg : 1 ≤ A * Real.exp (-(c / M * z)) := by
      rw [Real.exp_neg,← div_eq_mul_inv,one_le_div (Real.exp_pos _)]
      refine le_trans (Real.exp_le_exp.mpr ?_) ha
      rw [div_mul_eq_mul_div,div_le_iff₀ hM]
      exact mul_le_mul_of_nonneg_left he hc.le
    exact ⟨fun _ _ => measureReal_le_one.trans hg,fun _ _ => measureReal_le_one.trans hg⟩
  have h₁ := (one_le_div hK).mpr (hm.trans (le_of_not_ge he))
  have h₂ : C * Real.exp (-(c * (z / K))) ≤ A * Real.exp (-(c / M * z)) := by
    refine mul_le_mul hC (Real.exp_le_exp.mpr (neg_le_neg ?_)) (Real.exp_pos _).le hA.le
    rw [div_mul_eq_mul_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_left (mul_nonneg hc.le (zero_le_one.trans hz)) hK hm
  have eq : z / K * (K*b) = z*b := by rw [← mul_assoc,div_mul_cancel₀ _ hK.ne']
  obtain ⟨hu,hd⟩ := h Ω P N H (z/K) h₁
  constructor
  · intro J hJ
    refine le_trans (measureReal_mono ?_) ((hu J fun i hi j hj => (hJ i hi j hj).trans hw).trans h₂)
    rintro ω ⟨p,hp,y,hy,x,q,hq,he'⟩
    refine ⟨p,hp,y,hy,x,q,hq,?_⟩
    rw [eq]
    exact he'.trans_le (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (by linarith only [hl]) (abs_nonneg _)))
  · intro p hp
    simpa only [eq] using (hd p hp).trans h₂

lemma connect (h : Connect.{u} v τ (K*b) l C) (hb : 0 ≤ b)
    (hl : d ≤ l) (ha : C*K ≤ A) : Connect.{u} v τ b d A := by
  intro Ω _ P _ N H x hx
  refine le_trans (measureReal_mono ?_) (h Ω P N H x (hx.trans hl))
  intro ω hω
  exact lt_of_lt_of_le hω (WithBot.coe_le_coe.mpr (sub_le_sub_left
    (show C * (K*b) ≤ A*b by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ha hb) (τ*v)))

lemma terminal_of_bounded {g : ℝ → ℝ} {L B h : Time → ℝ} {cap : ℝ}
    {ν : Measure (Profile ℝ)} (V : Model.{u} g L ν) (E : Regular g L B h cap)
    (H : Auxiliary.{u} g B cap) (J : BoundedMultiplier.{u} g B cap) :
    Terminal.{u} (g 0) B h := by
  obtain ⟨C,c,hC,hc,haux⟩ := H
  obtain ⟨M,hM,j⟩ := J
  obtain ⟨R,hR,hb⟩ := E.2.2
  let A := max (Real.exp c) (max (C*M) (C*(1+M*R)))
  have ha : Real.exp c ≤ A := le_max_left _ _
  have hm : C*M ≤ A := le_trans (le_max_left _ _) (le_max_right _ _)
  have hd : C*(1+M*R) ≤ A := le_trans (le_max_right _ _) (le_max_right _ _)
  have hM' := zero_lt_one.trans_le hM
  have ht (T : Time) : ∃ τ : Time, 1 ≤ T →
      (τ : ℝ) ≤ A * T ∧ Tails.{u} (g 0) T (B T) (h T) A (c/M) ∧
      Connect.{u} (g 0) τ (B T) (Upright.Scale.reach B h T) A := by
    by_cases hT : 1 ≤ T
    · obtain ⟨K,⟨hk,hk'⟩,had⟩ := j T hT
      have hs := terminal_scale V.convex V.lip E.1.1 E.2.1 hk hT
      have hh := haux T hT K hk had T ⟨hT,le_rfl⟩
      rw [budget_end B K hT] at hs hh
      obtain ⟨ht,_,τ,hτ,hcon⟩ := hh
      have hB := zero_le_one.trans (E.2.1 T hT).1
      refine ⟨τ,fun _ => ⟨hτ.trans ?_,
        rescale ht hk hk' hc ((le_mul_of_one_le_right hC.le hM).trans hm) ha hs.1 hs.2.2.1,
        connect hcon hB hs.2.2.1 ((mul_le_mul_of_nonneg_left hk' hC.le).trans hm)⟩⟩
      have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
      have h1 : B T ≤ R * T := (hb T hT).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨zero_le_one.trans hT', by nlinarith⟩) hR.le)
      have h2 := mul_le_mul hk' h1 hB hM'.le
      linarith only [mul_le_mul_of_nonneg_left h2 hC.le,
        mul_le_mul_of_nonneg_right hd (show (0 : ℝ) ≤ T from T.val_nonneg)]
    · exact ⟨0,fun ht => (hT ht).elim⟩
  choose τ hτ using ht
  exact ⟨A,c/M,τ,(Real.exp_pos _).trans_le ha,div_pos hc hM',hτ⟩

end TetrominoDeposition.Sh.UprightScales.Mult
