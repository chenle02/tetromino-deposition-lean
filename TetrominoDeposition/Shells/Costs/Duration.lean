/-
Le Chen. The dual cost of one displacement over two nearby durations. Book, Chapter 16
(P:tt-cost, one box).
-/
module

public import TetrominoDeposition.Shells.Costs.MiddlePlace

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Costs

open Variables (Scales kappa)
open Tilted (gainAt)

/-- The scaled speed is bounded on a bounded range of tilts. -/
lemma gain_bounded {S : Scales} {v : ℝ → ℝ} (h : Dual.Standing S v) {P₀ : ℝ}
    (hP : 1 ≤ P₀) :
    ∃ G r₀ : ℝ, 0 < G ∧ S.t₀ ≤ r₀ ∧ ∀ r p : ℝ, r₀ ≤ r → |p| ≤ P₀ →
      r*kappa v (p/S.B r) ≤ G*S.B r := by
  have hR : 0 < S.R := zero_lt_one.trans_le h.physical.R_ge
  have ha := h.physical.a_pos
  have hPR : 1 ≤ P₀*S.R := one_le_mul_of_one_le_of_one_le hP h.physical.R_ge
  let m := (P₀*S.R)^(1/S.a)
  have hm : 1 ≤ m := Real.one_le_rpow hPR (by positivity)
  have hm₀ : 0 < m := by linarith only [hm]
  have hma : m^S.a = P₀*S.R := by
    simp only [m]
    rw [← Real.rpow_mul (by positivity),one_div_mul_cancel ha.ne',Real.rpow_one]
  refine ⟨S.R/(P₀*S.R)*m,m*S.t₀,by positivity,le_mul_of_one_le_left h.t₀_pos.le hm,?_⟩
  intro r p hr hp
  have hr' : 0 < r := (mul_pos hm₀ h.t₀_pos).trans_le hr
  have hB := h.B_pos hr'
  have h₁ := h.kappa_upper_K ((le_div_iff₀' hm₀).mpr hr) hm
  rw [hma,mul_div_cancel_right₀ _ hR.ne'] at h₁
  have h₂ : kappa v (p/S.B r) ≤ kappa v (P₀/S.B r) := by
    refine h.kappa_abs_le ?_
    rw [abs_div,abs_div,abs_of_pos hB,abs_of_pos (by linarith only [hP] : 0 < P₀)]
    exact div_le_div_of_nonneg_right hp hB.le
  have h₃ := (le_div_iff₀' hr').mp (h₂.trans h₁)
  refine h₃.trans (le_of_eq ?_)
  ring

/-- The cost t φ(d/t) changes by at most a multiple of the change of duration,
in the units of the scale r, up to a tolerance chosen beforehand. -/
lemma duration_cost {S : Scales} {v : ℝ → ℝ} (h : Dual.Standing S v) {Q ξ : ℝ} (hQ : 0 ≤ Q)
    (hξ : 0 < ξ) :
    ∃ G r₀ : ℝ, 0 < G ∧ S.t₀ ≤ r₀ ∧ ∀ r t t' d : ℝ, r₀ ≤ r → 0 < t → 0 < t' →
      |d/t| ≤ Q*S.u r → |d/t'| ≤ Q*S.u r →
      t*Dual.phi v (d/t) ≤ t'*Dual.phi v (d/t')+(ξ*t+G*|t'-t|)/r*S.B r := by
  obtain ⟨F,P₀,r₁,hP,hr₁,hF,hg⟩ := tilt_grid h hQ hξ
  obtain ⟨P₁,r₂,-,-,hb⟩ := phi_close h hQ hξ
  obtain ⟨G,r₃,hG,-,hGb⟩ := gain_bounded h hP
  refine ⟨G,max r₁ (max r₂ r₃),hG,hr₁.trans (le_max_left _ _),?_⟩
  intro r t t' d hr ht ht' hd hd'
  have hrt : S.t₀ ≤ r := (hr₁.trans (le_max_left _ _)).trans hr
  have hr' : 0 < r := h.t₀_pos.trans_le hrt
  have hB := h.B_pos hr'
  have hu := h.u_pos hr'
  rw [← le_div_iff₀' ht]
  refine Dual.phi_le fun s => ?_
  rw [le_div_iff₀' ht]
  have hx : |d/t/S.u r| ≤ Q := by rwa [abs_div,abs_of_pos hu,div_le_iff₀ hu]
  obtain ⟨p,hp,hle⟩ := hg r (d/t/S.u r) ((le_max_left _ _).trans hr) hx (s*S.B r)
  have h₁ : t*(s*(d/t)-kappa v s) ≤ t*(p/S.B r*(d/t)-kappa v (p/S.B r))+ξ*t/r*S.B r := by
    have e : ∀ l : ℝ, t*(l*(d/t)-kappa v l) =
        t/r*S.B r*(l*S.B r*(d/t/S.u r)-gainAt S v r (l*S.B r)) := by
      intro l
      unfold gainAt
      rw [mul_div_cancel_right₀ _ hB.ne',Dual.u_eq]
      field_simp
    rw [e s,e (p/S.B r),div_mul_cancel₀ _ hB.ne']
    have := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ t/r*S.B r)
    refine this.trans (le_of_eq ?_)
    ring
  have h₂ := mul_le_mul_of_nonneg_left
    (Dual.value_le_phi (hb r (d/t') (((le_max_left _ _).trans (le_max_right _ _)).trans hr) hd').1 (p/S.B r)) ht'.le
  have h₃ : (t'-t)*kappa v (p/S.B r) ≤ G*|t'-t|/r*S.B r := by
    have hk := h.kappa_nonneg (p/S.B r)
    have h₄ : kappa v (p/S.B r) ≤ G*S.B r/r := by
      rw [le_div_iff₀' hr']; exact hGb r p (((le_max_right _ _).trans (le_max_right _ _)).trans hr) (hF p hp)
    calc _ ≤ |t'-t| * (G*S.B r/r) :=
          mul_le_mul (le_abs_self _) h₄ hk (abs_nonneg _)
      _ = _ := by ring
  have e₁ : t*(p/S.B r*(d/t)-kappa v (p/S.B r)) = p/S.B r*d-t*kappa v (p/S.B r) := by
    field_simp
  have e₂ : t'*(p/S.B r*(d/t')-kappa v (p/S.B r)) = p/S.B r*d-t'*kappa v (p/S.B r) := by
    field_simp
  have e₃ : (ξ*t+G*|t'-t|)/r*S.B r = ξ*t/r*S.B r+G*|t'-t|/r*S.B r := by ring
  linarith only [h₁,h₂,h₃,e₁,e₂,e₃]

end TetrominoDeposition.Shells.Costs
