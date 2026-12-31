/-
Le Chen. Opposite directions give a positive second difference at a finite slope. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.CurvatureOffers

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame.Curvature

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : LocalData Ω} {ν : Gaussian.Law} [IsProbabilityMeasure ν] {α : unitInterval}
  {d : ℝ≥0} {t r : ℕ}

lemma gain_one (hl : LocalBounds P D ν) :
    ∃ G : ℝ, 0 < G ∧ ∀ᶠ t : ℕ in atTop,
      (∫ w, D.gain t 0 w ∂P.prod ν) ≤ G*D.B t := by
  obtain ⟨G,hG,he⟩ := hl.1 1 le_rfl
  refine ⟨G,hG,?_⟩
  filter_upwards [he] with t h
  have hs : (t : Time) ≤ 2 * (t : Time) := by rw [two_mul]; exact le_add_of_nonneg_right bot_le
  obtain ⟨_,hi,hb⟩ := h t hs 0
  simp only [Real.rpow_one] at hi hb
  exact (integral_mono ((gain_L2 hl t).integrable one_le_two) hi
    (fun w => le_abs_self _)).trans hb

lemma sign_cost {c C G H B z e p : ℝ} (hc : 0 < c) (hH : 0 < H)
    (hb : 0 < B) (hh : H*c = G+1+(1+1/c)*C) (he : e ≤ C)
    (τ : Bool) (hz : c*B^2 ≤ (if τ then 1 else -1)*z)
    (hp : p = (if τ then 1 else -1) * (H/B)) :
    (G+1)*B ≤ p*z - ((1+1/c)*B)*e := by
  have h₁ := mul_le_mul_of_nonneg_left hz (show 0 ≤ H/B by positivity)
  rw [show H/B * (c*B^2) = (H*c)*B by field_simp, hh] at h₁
  have h₂ := mul_le_mul_of_nonneg_left he (show 0 ≤ (1+1/c)*B by positivity)
  rw [hp]
  linarith only [h₁,h₂]

lemma competitors (hw : Gaussian.Walk ν d) (hc : MarkedClocks α P D.N D.A)
    (hs : Scales D) (ho : EndDirections P D) (hl : LocalBounds P D ν) :
    ∃ A H : ℝ, 0 < A ∧ 0 < H ∧ ∀ᶠ t : ℕ in atTop, ∀ r : ℕ, A * D.width t ≤ r →
      2*D.B t ≤ ∫ w, changeAt D t r (H/D.B t) w ∂P.prod ν := by
  let μ := volume.restrict (Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  obtain ⟨c,C,hc',hC,he⟩ := ho
  obtain ⟨G,hG,hg⟩ := gain_one hl
  obtain ⟨_,_,hB⟩ := hs
  let H := (G+1+(1+1/c)*C)/c
  have hH : 0 < H := by unfold H; positivity
  have hh : H*c = G+1+(1+1/c)*C := div_mul_cancel₀ _ hc'.ne'
  refine ⟨4*H/c^2,H,by positivity,hH,?_⟩
  filter_upwards [he,hg,hB] with t ht h hBt r hr
  have hb := zero_lt_one.trans_le hBt.1
  obtain ⟨Z,Q,_,hq,hz⟩ := ht
  have claim (τ : Bool) :
      (G+1)*D.B t ≤ ∫ w, rampValue D t r w
        ((if τ then 1 else -1) * (H/D.B t)) ∂P.prod ν := by
    obtain ⟨hi,hm,hi',hm'⟩ := hz τ
    have hp : |(if τ then 1 else -1) * (H/D.B t)| = H/D.B t := by
      cases τ <;> simp [abs_of_pos (div_pos hH hb)]
    exact (sign_cost hc' hH hb hh hm' τ hm rfl).trans
      (offer_mean (μ := μ) (Z := Z τ) (Q := Q τ) hw hc hl hc' hb hH hr hp
        (hq.mono fun w hw' => hw' τ) hi hi')
  have hi := ramp_int hw hc hl t r
  have h₁ := claim true
  have h₂ := claim false
  simp only [ite_true, Bool.false_eq_true, ite_false, one_mul, neg_one_mul] at h₁ h₂
  unfold changeAt bend
  rw [integral_sub ((hi _).fun_add (hi _)) ((hi 0).const_mul _), integral_add (hi _) (hi _),
    integral_const_mul, integral_congr_ae (ramp_center (P := P) hw D t r)]
  linarith only [h,h₁,h₂]

end TetrominoDeposition.Endgame.Curvature
