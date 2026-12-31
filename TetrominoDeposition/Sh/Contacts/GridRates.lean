/-
Le Chen. One threshold for both ranges in the bad slab estimate. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Contacts.GridPowers

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh.Contacts.GridRates

variable {p om c K L x m ℓ y : ℝ}

def cutoff (p K L c : ℝ) : ℝ :=
  max 4 (max K (max (2*L/c) ((16*((p+5)*(K+2))/c)^8)))

lemma cutoff_one (p K L c : ℝ) : 1 ≤ cutoff p K L c :=
  (by norm_num : (1:ℝ) ≤ 4).trans (le_max_left _ _)

lemma pay_prefactor (ho' : om < 1/4) (hp : 0 ≤ p) (hc : 0 < c) (hK : 1 ≤ K)
    (hx : cutoff p K L c ≤ x) (hl : x ≤ ℓ) (hu : ℓ ≤ x^3)
    (hm : x^p ≤ m) (hm' : m ≤ 2*x^p) (hy : 1 ≤ y) :
    K * (1 + (x+m*ℓ)*y)^K * Real.exp (-(c*x^(1/4:ℝ)*y^(1-om/4))) * (m+1)
      ≤ Real.exp (-(c/2*y^(1-om/4))) := by
  have hx₁ := (cutoff_one p K L c).trans hx
  simp only [cutoff, max_le_iff] at hx
  obtain ⟨hx₄, hkx, _, hbig⟩ := hx
  have hℓ₁ := hx₁.trans hl
  have hm₁ := (Real.one_le_rpow hx₁ hp).trans hm
  have hx₀ := zero_le_one.trans hx₁
  have hm₀ := zero_le_one.trans hm₁
  have hmR : m ≤ x+m*ℓ :=
    (le_mul_of_one_le_right hm₀ hℓ₁).trans (le_add_of_nonneg_left hx₀)
  have hxR : x ≤ x+m*ℓ := le_add_of_nonneg_right (mul_nonneg hm₀ (zero_le_one.trans hℓ₁))
  have a := price hp hx₄ hy hK hkx hmR hxR (radius hp hx₄ hu hm' hm₀)
  have b := poly (e := (p+5)*(K+2)) hc (by positivity)
    (one_le_mul_of_one_le_of_one_le hx₁ hy) (hbig.trans (le_mul_of_one_le_right hx₀ hy))
  have hv : c/2 * (x*y)^(1/4:ℝ) ≤ c/2 * x^(1/4:ℝ) * y^(1-om/4) := by
    rw [Real.mul_rpow hx₀ (zero_le_one.trans hy), ← mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hy (by linarith only [ho'])) (by positivity)
  have hr : c/2 * y^(1-om/4) ≤ c/2 * x^(1/4:ℝ) * y^(1-om/4) :=
    mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hx₁ (by norm_num)))
      (by positivity)
  rw [mul_right_comm (K * _) _ (m+1)]
  refine (mul_le_mul_of_nonneg_right (a.trans b) (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith only [hv, hr])

lemma at_cutoff (hL : 1 ≤ L) (ho : 0 < om) (ho' : om < 1/4) (hp : 16 / om < p)
    (hc : 0 < c) (hK : 1 ≤ K) (hx : cutoff p K L c ≤ x) (hl : x ≤ ℓ) (hu : ℓ ≤ x^3)
    (hm : x^p ≤ m) (hm' : m ≤ 2*x^p) (hy : 1 ≤ y) :
    let R := x + m*ℓ
    let q := K * (1+R*y)^K * Real.exp (-(c*x^(1/4:ℝ)*y^(1-om/4)))
    (y ≤ m → q ≤ Real.exp (-((m*ℓ)^(1-om)*(L*y/m))) / (m+1)) ∧
    (m ≤ y → q ≤ Real.exp (-((y*ℓ)^(1-om)))) := by
  intro R q
  have hp₀ : 0 ≤ p := (show 0 ≤ 16/om by positivity).trans hp.le
  have hx₁ := (cutoff_one p K L c).trans hx
  have hm₁ := (Real.one_le_rpow hx₁ hp₀).trans hm
  have hbig : 2*L/c ≤ x := by
    simp only [cutoff, max_le_iff] at hx
    exact hx.2.2.1
  have hs := reserve ho hp hc hL hx₁ hbig hl hu hm
  have ht : q * (m+1) ≤ Real.exp (-(c/2*y^(1-om/4))) :=
    pay_prefactor ho' hp₀ hc hK hx hl hu hm hm' hy
  constructor
  · intro hym
    rw [le_div_iff₀ (by linarith only [hm₁])]
    exact ht.trans (Real.exp_le_exp.mpr (neg_le_neg (below ho hc hm₁ hy (hx₁.trans hl) hs hym)))
  · intro hmy
    have hℓ := hx₁.trans hl
    have hq : 0 ≤ q := by
      dsimp only [q, R]
      positivity
    refine (le_mul_of_one_le_right hq (show 1 ≤ m+1 by linarith only [hm₁])).trans
      (ht.trans ?_)
    exact Real.exp_le_exp.mpr (neg_le_neg (above ho hc hL hm₁ hy hℓ hs hmy))

lemma bounds (L : ℕ) (hL : 1 ≤ L) (ho : 0 < om) (ho' : om < 1/4)
    (hp : 16 / om < p) (hc : 0 < c) (hK : 1 ≤ K) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ x ℓ m y : ℝ, H ≤ x → x ≤ ℓ → ℓ ≤ x^3 →
      x^p ≤ m → m ≤ 2*x^p → 1 ≤ y →
      let R := x + m*ℓ
      let q := K * (1+R*y)^K * Real.exp (-(c*x^(1/4:ℝ)*y^(1-om/4)))
      (y ≤ m → q ≤ Real.exp (-((m*ℓ)^(1-om)*((L:ℝ)*y/m))) / (m+1)) ∧
      (m ≤ y → q ≤ Real.exp (-((y*ℓ)^(1-om)))) :=
  ⟨cutoff p K L c, cutoff_one _ _ _ _, fun _ _ _ _ hx hl hu hm hm' hy =>
    at_cutoff (L := (L:ℝ)) (by exact_mod_cast hL) ho ho' hp hc hK hx hl hu hm hm' hy⟩

end TetrominoDeposition.Sh.Contacts.GridRates
