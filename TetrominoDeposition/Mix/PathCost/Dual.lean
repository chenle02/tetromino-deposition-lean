/-
Le Chen. L:mix-dual. The estimates of the deterministic dual with
constants that depend on R, a, b only. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.PathCost.Scale

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix.PathCost

open Ages (Diagram)
open Shells.Dual (Standing phi values)
open Shells.Dual.Standing (m₀ K)
open Shells.Variables (Scales kappa)

section Estimates

variable {S : Scales} {v : ℝ → ℝ} (h : Standing S v)
include h

/-- The first age of the comparison E:tt-dual. -/
lemma first_le {r : ℝ} (hr : S.t₀ * m₀ S ≤ r) : S.t₀ ≤ r :=
  (le_mul_of_one_le_right h.t₀_pos.le h.one_le_m₀).trans hr

/-- φ at the velocities of two ages r ≤ s. -/
lemma phi_later {r s : ℝ} (hr : S.t₀ * m₀ S ≤ r) (hs : r ≤ s) :
    phi v (S.u s) ≤ 2 * K S ^ 2 * (S.B s / S.B r * (r / s)) * phi v (S.u r) := by
  have hr0 := h.t₀_pos.trans_le (first_le h hr)
  have hs0 := hr0.trans_le hs
  have hK := h.K_pos
  have hB := h.B_pos hr0
  have hB' := h.B_pos hs0
  obtain ⟨-, hlo, -⟩ := h.comparison_at hr
  obtain ⟨-, -, hhi, -⟩ := h.comparison_at (hr.trans hs)
  calc phi v (S.u s) ≤ K S * S.B s / s := hhi
    _ = 2 * K S ^ 2 * (S.B s / S.B r * (r / s)) * (S.B r / (2 * K S * r)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by positivity)

lemma phi_earlier {r s : ℝ} (hr : S.t₀ * m₀ S ≤ r) (hs : r ≤ s) :
    phi v (S.u r) ≤ 2 * K S ^ 2 * (s / r) * phi v (S.u s) := by
  have hr0 := h.t₀_pos.trans_le (first_le h hr)
  have hs0 := hr0.trans_le hs
  have hK := h.K_pos
  have hB' := h.B_pos hs0
  obtain ⟨-, -, hhi, -⟩ := h.comparison_at hr
  obtain ⟨-, hlo, -⟩ := h.comparison_at (hr.trans hs)
  calc phi v (S.u r) ≤ K S * S.B r / r := hhi
    _ ≤ K S * S.B s / r := by
        have := h.B_mono hr0 hs
        gcongr
    _ = 2 * K S ^ 2 * (s / r) * (S.B s / (2 * K S * s)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by positivity)

/-- φ(l q) ≤ C l^(1+a) φ(q) up to the velocity of the age r. -/
lemma phi_small {r q l : ℝ} (hr : S.t₀ * m₀ S ≤ r) (hq : 0 < q) (hqr : q ≤ S.u r) (hl : 0 < l)
    (hl1 : l ≤ 1) : phi v (l * q) ≤ 2 * K S ^ 2 * S.R * l ^ (1 + S.a) * phi v q := by
  obtain ⟨r₁, hr₁, rfl⟩ := h.exists_u_eq (first_le h hr) hq hqr
  have hr' := hr.trans hr₁
  obtain ⟨s, hs, hse⟩ := h.exists_u_eq (first_le h hr') (mul_pos hl hq)
    (mul_le_of_le_one_left hq.le hl1)
  have hr0 := h.t₀_pos.trans_le (first_le h hr')
  have hs0 := hr0.trans_le hs
  have hK := h.K_pos
  have hR := h.R_pos
  have hB := h.B_pos hr0
  have hB' := h.B_pos hs0
  have hBB := h.B_mono hr0 hs
  have hτ : 0 < s / r₁ := div_pos hs0 hr0
  have hle : l = (S.B s / S.B r₁) ^ 2 * (r₁ / s) := by
    rw [Shells.Dual.u_eq, Shells.Dual.u_eq] at hse
    field_simp at hse ⊢
    linarith
  have h1 : 1 ≤ S.B s / S.B r₁ := (one_le_div hB).2 hBB
  have h2 : (s / r₁)⁻¹ ≤ l := by
    rw [hle, inv_div]
    exact le_mul_of_one_le_left (div_pos hr0 hs0).le (one_le_pow₀ h1)
  have h3 : l⁻¹ ^ S.a ≤ S.R * (S.B s / S.B r₁) := by
    have h4 := (h.physical.ratios r₁ s (first_le h hr') hs).1
    rw [div_le_iff₀ hR] at h4
    refine (Real.rpow_le_rpow (inv_pos.2 hl).le (inv_le_of_inv_le₀ hτ h2) h.a_pos.le).trans ?_
    linarith
  have hla : 0 < l ^ S.a := Real.rpow_pos_of_pos hl _
  have h5 : 1 ≤ S.R * l ^ S.a * (S.B s / S.B r₁) := by
    rw [Real.inv_rpow hl.le, inv_le_iff_one_le_mul₀ hla] at h3
    linarith
  have h6 : S.B s / S.B r₁ * (r₁ / s) ≤ S.R * l ^ (1 + S.a) := by
    have h7 : 0 ≤ S.B s / S.B r₁ * (r₁ / s) := by positivity
    calc S.B s / S.B r₁ * (r₁ / s)
        ≤ S.B s / S.B r₁ * (r₁ / s) * (S.R * l ^ S.a * (S.B s / S.B r₁)) :=
          le_mul_of_one_le_right h7 h5
      _ = S.R * (((S.B s / S.B r₁) ^ 2 * (r₁ / s)) * l ^ S.a) := by ring
      _ = S.R * l ^ (1 + S.a) := by rw [← hle, Real.rpow_add hl, Real.rpow_one]
  rw [← hse]
  have h0 : 0 ≤ phi v (S.u r₁) := Shells.Dual.phi_nonneg (h.comparison_at hr').1
  calc phi v (S.u s) ≤ 2 * K S ^ 2 * (S.B s / S.B r₁ * (r₁ / s)) * phi v (S.u r₁) :=
        phi_later h hr' hs
    _ ≤ 2 * K S ^ 2 * (S.R * l ^ (1 + S.a)) * phi v (S.u r₁) := by gcongr
    _ = _ := by ring

/-- φ(j q) ≤ C j^h φ(q) up to the velocity of the age r. -/
lemma phi_large {r q j : ℝ} (hr : S.t₀ * m₀ S ≤ r) (hj : 1 ≤ j) (hq : 0 < q)
    (hqr : j * q ≤ S.u r) : phi v (j * q) ≤
      2 * K S ^ 2 * (S.R ^ 2) ^ (1 - 2 * S.b)⁻¹ * j ^ (1 - 2 * S.b)⁻¹ * phi v q := by
  have hj0 : 0 < j := one_pos.trans_le hj
  obtain ⟨r₁, hr₁, he⟩ := h.exists_u_eq (first_le h hr) (mul_pos hj0 hq) hqr
  have hr' := hr.trans hr₁
  obtain ⟨s, hs, rfl⟩ := h.exists_u_eq (first_le h hr') hq
    (he ▸ le_mul_of_one_le_left hq.le hj)
  have hr0 := h.t₀_pos.trans_le (first_le h hr')
  have hs0 := hr0.trans_le hs
  have hK := h.K_pos
  have hR := h.R_pos
  have hB := h.B_pos hr0
  have hB' := h.B_pos hs0
  have hb : 0 < 1 - 2 * S.b := by linarith [h.b_lt]
  have hτ : 0 < s / r₁ := div_pos hs0 hr0
  have h1 := (h.physical.ratios r₁ s (first_le h hr') hs).2.1
  have h2 : (S.B s / S.B r₁) ^ 2 * j = s / r₁ := by
    rw [Shells.Dual.u_eq, Shells.Dual.u_eq] at he
    field_simp at he ⊢
    linarith
  have h3 : (s / r₁) ^ (1 - 2 * S.b) ≤ S.R ^ 2 * j := by
    have h4 : s / r₁ ≤ S.R ^ 2 * (s / r₁) ^ (2 * S.b) * j := by
      have h5 : (S.B s / S.B r₁) ^ 2 ≤ (S.R * (s / r₁) ^ S.b) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      have h6 : ((s / r₁) ^ S.b) ^ 2 = (s / r₁) ^ (2 * S.b) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.le, mul_comm]
        norm_num
      rw [mul_pow, h6] at h5
      calc s / r₁ = (S.B s / S.B r₁) ^ 2 * j := h2.symm
        _ ≤ _ := mul_le_mul_of_nonneg_right h5 hj0.le
    rw [Real.rpow_sub hτ, Real.rpow_one, div_le_iff₀ (Real.rpow_pos_of_pos hτ _)]
    linarith
  have h7 : s / r₁ ≤ (S.R ^ 2) ^ (1 - 2 * S.b)⁻¹ * j ^ (1 - 2 * S.b)⁻¹ := by
    rw [← Real.mul_rpow (by positivity) hj0.le]
    calc s / r₁ = ((s / r₁) ^ (1 - 2 * S.b)) ^ (1 - 2 * S.b)⁻¹ :=
          (Real.rpow_rpow_inv hτ.le hb.ne').symm
      _ ≤ _ := Real.rpow_le_rpow (by positivity) h3 (inv_pos.2 hb).le
  have h0 : 0 ≤ phi v (S.u s) := Shells.Dual.phi_nonneg (h.comparison_at (hr'.trans hs)).1
  rw [← he]
  calc phi v (S.u r₁) ≤ 2 * K S ^ 2 * (s / r₁) * phi v (S.u s) := phi_earlier h hr' hs
    _ ≤ 2 * K S ^ 2 * ((S.R ^ 2) ^ (1 - 2 * S.b)⁻¹ * j ^ (1 - 2 * S.b)⁻¹) * phi v (S.u s) := by
        gcongr
    _ = _ := by ring

/-- φ is finite up to a velocity where it is finite. -/
lemma values_bdd {q q' : ℝ} (hq : |q| ≤ q') (hb : BddAbove (values v q')) :
    BddAbove (values v q) := by
  refine Shells.Dual.bddAbove_values (M := phi v q') fun p => ?_
  refine le_trans ?_ (Shells.Dual.value_le_phi hb |p|)
  rw [h.kappa_abs]
  have h1 : p * q ≤ |p| * q' := (le_abs_self _).trans <| by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hq (abs_nonneg p)
  linarith

/-- The bound I(P) of r κ(p/B)/B for |p| ≤ P. -/
lemma cost_bdd {r p P : ℝ} (hP : 1 ≤ P) (hp : |p| ≤ P) (hr : S.t₀ * (S.R * P) ^ S.a⁻¹ ≤ r) :
    r * kappa v (p / S.B r) / S.B r ≤ (S.R * P) ^ S.a⁻¹ := by
  have hR := h.R_pos
  have hP0 : 0 < P := one_pos.trans_le hP
  have hRP : 1 ≤ S.R * P := one_le_mul_of_one_le_of_one_le h.physical.R_ge hP
  set m := (S.R * P) ^ S.a⁻¹ with hm
  have hm1 : 1 ≤ m := Real.one_le_rpow hRP (inv_nonneg.2 h.a_pos.le)
  have hm0 : 0 < m := one_pos.trans_le hm1
  have hma : m ^ S.a = S.R * P := Real.rpow_inv_rpow (by positivity) h.a_pos.ne'
  have hr0 : 0 < r := (mul_pos h.t₀_pos hm0).trans_le hr
  have hB := h.B_pos hr0
  have hk := h.kappa_upper_K ((le_div_iff₀ hm0).2 hr) hm1
  rw [hma, show S.R * P / S.R = P by field_simp] at hk
  have hk2 : kappa v (p / S.B r) ≤ kappa v (P / S.B r) := by
    refine h.kappa_abs_le ?_
    rw [abs_div, abs_of_pos hB, abs_of_pos (div_pos hP0 hB)]
    exact div_le_div_of_nonneg_right hp hB.le
  calc r * kappa v (p / S.B r) / S.B r
      ≤ r * (S.R * S.B r / (S.R * P) * m / r) / S.B r := by
        have := hk2.trans hk
        gcongr
    _ = m / P := by field_simp
    _ ≤ m := div_le_self hm0.le hP

end Estimates

universe v

/-- The constant K of the comparison E:tt-dual. -/
def dualK (b R : ℝ) : ℝ := R * ((2 * R ^ 2) ^ (1 - 2 * b)⁻¹) ^ b

/-- **L:mix-dual**, from the scale and E:mix-43. -/
theorem uniformDualCost (HS : UniformScale.{v}) (HP : UniformPowerRatio.{v}) :
    UniformDualCost.{v} := by
  obtain ⟨t₀, a, b, R, ht₀, ha, hab, hb, hR, H⟩ := standing HS HP
  have hR0 : 0 < R := one_pos.trans_le hR
  have hb0 : 0 < 1 - 2 * b := by linarith
  have hm1 : 1 ≤ (2 * R ^ 2) ^ (1 - 2 * b)⁻¹ :=
    Real.one_le_rpow (by nlinarith) (inv_pos.2 hb0).le
  have hK : 0 < dualK b R := by unfold dualK; positivity
  set C₁ := 2 * dualK b R ^ 2 * (R ^ 2) ^ (1 - 2 * b)⁻¹
  set C₂ := 2 * dualK b R ^ 2 * R
  set C := max (max 1 (dualK b R)) (max C₁ C₂)
  have hC1 : 1 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCK : dualK b R ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hCC₁ : C₁ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCC₂ : C₂ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨⟨1 / (2 * dualK b R), C, a, (1 - 2 * b)⁻¹, t₀ * (2 * R ^ 2) ^ (1 - 2 * b)⁻¹,
    by positivity, hC1, ha, inv_pos.2 hb0, one_le_mul_of_one_le_of_one_le ht₀ hm1, ?_⟩, ?_⟩
  · intro S _ X r A hr hA
    have h := H S X
    have hr' : (ages X t₀ a b R).t₀ * m₀ (ages X t₀ a b R) ≤ r := hr
    have hr0 : 0 < r := h.t₀_pos.trans_le (first_le h hr')
    have hA0 : 0 < A := one_pos.trans_le hA.1
    have hB : (ages X t₀ a b R).B r = A := scale_eq hr0 hA
    have hu : (ages X t₀ a b R).u r = A ^ 2 / r := by rw [Shells.Dual.u_eq, hB]
    obtain ⟨hbd, hlo, hhi, hat, hsl⟩ := h.comparison_at hr'
    rw [hu, hB] at hlo hhi
    rw [hu] at hbd hat
    rw [hu, hB] at hsl
    have hnn : ∀ q, |q| ≤ A ^ 2 / r → 0 ≤ phi X.speed q := fun q hq =>
      Shells.Dual.phi_nonneg (values_bdd h hq hbd)
    refine ⟨⟨?_, ?_, hat, fun p hp => ?_⟩, fun q hq => values_bdd h hq hbd, ?_, ?_⟩
    · calc 1 / (2 * dualK b R) * (A / r) = A / (2 * dualK b R * r) := by field_simp
        _ ≤ _ := hlo
    · calc phi X.speed (A ^ 2 / r) ≤ dualK b R * A / r := hhi
        _ = dualK b R * (A / r) := by ring
        _ ≤ C * (A / r) := by gcongr
    · obtain ⟨h1, h2⟩ := hsl p hp
      exact ⟨h1.le, h2.trans (div_le_div_of_nonneg_right hCK hA0.le)⟩
    · intro j q hj hq hjq
      have hqq : q ≤ j * q := le_mul_of_one_le_left hq.le hj
      have h0 := hnn q (by rw [abs_of_pos hq]; exact hqq.trans hjq)
      have hj' : 0 ≤ j ^ (1 - 2 * b)⁻¹ := Real.rpow_nonneg (by linarith) _
      refine (phi_large h hr' hj hq (hjq.trans hu.ge)).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC₁ hj') h0
    · intro l q hl hl1 hq hqr
      have h0 := hnn q (by rwa [abs_of_pos hq])
      have hl' : 0 ≤ l ^ (1 + a) := Real.rpow_nonneg hl.le _
      refine (phi_small h hr' hq (hqr.trans hu.ge) hl hl1).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC₂ hl') h0
  · intro P _
    have hP : 1 ≤ max P 1 := le_max_right _ _
    have hm : 1 ≤ (R * max P 1) ^ a⁻¹ :=
      Real.one_le_rpow (one_le_mul_of_one_le_of_one_le hR hP) (inv_pos.2 ha).le
    refine ⟨(R * max P 1) ^ a⁻¹, t₀ * (R * max P 1) ^ a⁻¹, hm,
      one_le_mul_of_one_le_of_one_le ht₀ hm, fun S _ X r A p hr hA hp => ?_⟩
    have hr0 : 0 < r := by
      have : 0 < t₀ * (R * max P 1) ^ a⁻¹ := by positivity
      exact this.trans_le hr
    have h1 := cost_bdd (H S X) hP (hp.trans (le_max_left _ _)) hr
    rwa [show (ages X t₀ a b R).B r = A from scale_eq hr0 hA] at h1

end TetrominoDeposition.Mix.PathCost
