/-
Le Chen. Powers in the two ranges of dyadic scale. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Contacts.GridPolynomial

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh.Contacts.GridRates

variable {p om c L x m ℓ y : ℝ}

/-- The same power of m pays for the slab length and the fixed multiplicity
in both ranges. The factor x^(1/4) is still available for polynomial losses. -/
lemma reserve (ho : 0 < om) (hp : 16 / om < p) (hc : 0 < c) (hL : 1 ≤ L)
    (hx : 1 ≤ x) (hbig : 2 * L / c ≤ x) (hl : x ≤ ℓ) (hu : ℓ ≤ x^3) (hm : x^p ≤ m) :
    L * ℓ^(1-om) ≤ c/2 * m^(3*om/4) := by
  have hx₀ := zero_le_one.trans hx
  have he : ((4 : ℕ) : ℝ) ≤ p * (3*om/4) := by
    push_cast
    linarith only [(div_lt_iff₀ ho).mp hp]
  have hat : x^4 ≤ m^(3*om/4) := by
    refine le_trans ?_ (Real.rpow_le_rpow (Real.rpow_nonneg hx₀ _) hm (by positivity))
    rw [← Real.rpow_mul hx₀]
    exact (Real.rpow_natCast x 4).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hx he)
  have hL' : L ≤ c/2 * x := by linarith only [(div_le_iff₀ hc).mp hbig]
  have hl' : ℓ^(1-om) ≤ x^3 :=
    (Real.rpow_le_self_of_one_le (hx.trans hl) (sub_le_self _ ho.le)).trans hu
  calc
    _ ≤ L * x^3 := mul_le_mul_of_nonneg_left hl' (zero_le_one.trans hL)
    _ ≤ c/2 * x * x^3 := mul_le_mul_of_nonneg_right hL' (by positivity)
    _ = c/2 * x^4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hat (by positivity)

/-- Below m the required exponent is linear in the dyadic scale y. -/
lemma below (ho : 0 < om) (hc : 0 < c) (hm : 1 ≤ m) (hy : 1 ≤ y)
    (hl : 1 ≤ ℓ) (hs : L * ℓ^(1-om) ≤ c/2 * m^(3*om/4)) (hym : y ≤ m) :
    (m*ℓ)^(1-om) * (L*y/m) ≤ c/2 * y^(1-om/4) := by
  have hm₀ := zero_lt_one.trans_le hm
  have hy₀ := zero_lt_one.trans_le hy
  have hl₀ := zero_lt_one.trans_le hl
  have hpow := Real.rpow_le_rpow hy₀.le hym (show 0 ≤ om/4 by positivity)
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hm₀ om)
  calc
    _ = L * ℓ^(1-om) * (y^(1-om/4) * y^(om/4)) := by
      rw [Real.mul_rpow hm₀.le hl₀.le, ← Real.rpow_add hy₀, sub_add_cancel, Real.rpow_one]
      calc
        _ = (m^(1-om) * m^om / m) * (L * ℓ^(1-om) * y) := by
          simp only [div_eq_mul_inv]
          ring
        _ = _ := by rw [← Real.rpow_add hm₀, sub_add_cancel, Real.rpow_one,
          div_self hm₀.ne', one_mul]
    _ ≤ c/2 * m^(3*om/4) * (y^(1-om/4) * m^(om/4)) :=
      mul_le_mul hs (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)
        (by positivity)
    _ = c/2 * y^(1-om/4) * (m^(3*om/4) * m^(om/4)) := by ring
    _ = _ := by rw [← Real.rpow_add hm₀, show 3*om/4+om/4 = om by ring]

/-- At or above m the additional power is supplied by y itself. -/
lemma above (ho : 0 < om) (hc : 0 < c) (hL : 1 ≤ L)
    (hm : 1 ≤ m) (hy : 1 ≤ y) (hl : 1 ≤ ℓ)
    (hs : L * ℓ^(1-om) ≤ c/2 * m^(3*om/4)) (hmy : m ≤ y) :
    (y*ℓ)^(1-om) ≤ c/2 * y^(1-om/4) := by
  have hy₀ := zero_lt_one.trans_le hy
  have hl₀ := zero_lt_one.trans_le hl
  have hpow := Real.rpow_le_rpow (zero_le_one.trans hm) hmy
    (show 0 ≤ 3*om/4 by positivity)
  have H : ℓ^(1-om) ≤ c/2 * y^(3*om/4) :=
    ((le_mul_of_one_le_left (by positivity) hL).trans hs).trans
      (mul_le_mul_of_nonneg_left hpow (by positivity))
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hy₀ (3*om/4))
  calc
    _ = ℓ^(1-om) * y^(1-om/4) := by
      rw [Real.mul_rpow hy₀.le hl₀.le, mul_comm (y^(1-om)), mul_assoc, ← Real.rpow_add hy₀,
        show 1-om+3*om/4 = 1-om/4 by ring]
    _ ≤ c/2 * y^(3*om/4) * y^(1-om/4) := mul_le_mul_of_nonneg_right H (by positivity)
    _ = _ := by ring

end TetrominoDeposition.Sh.Contacts.GridRates
