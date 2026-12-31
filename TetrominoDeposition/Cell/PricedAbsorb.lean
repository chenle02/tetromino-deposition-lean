/-
Le Chen. Absorbing the dyadic sum when the first bound is a power of the allowance and the
target carries a scale T. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.FixedCountAbsorb

@[expose] public section
noncomputable section

open Set
open scoped ENNReal

namespace TetrominoDeposition.Cell.FixedCount

/-- A power is at most a multiple of the exponential of a small power. -/
lemma power_exp {A γ : ℝ} (hA : 0 < A) (hγ : 0 < γ) (m : ℕ) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : ℝ, 1 ≤ x → x^m ≤ R * Real.exp (A * x^γ) := by
  obtain ⟨r,hr⟩ := exists_nat_ge ((m:ℝ)/γ)
  have hr' : (m:ℝ) ≤ γ * r := by rw [div_le_iff₀ hγ] at hr; linarith
  have f0 : (0:ℝ) < r.factorial := by exact_mod_cast r.factorial_pos
  refine ⟨r.factorial / A^r,by positivity,fun x hx => ?_⟩
  have x0 : 0 < x := by linarith
  have e₁ : x^m ≤ (x^γ)^r := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast (x^γ), ← Real.rpow_mul x0.le]
    exact Real.rpow_le_rpow_of_exponent_le hx hr'
  have e₂ := Real.pow_div_factorial_le_exp (A * x^γ) (by positivity) r
  rw [mul_pow, div_le_iff₀ f0] at e₂
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right e₁ (show 0 ≤ A^r by positivity)]

/-- The supremum argument for a function bounded by a power of x. The constant C
depends on neither the power, nor its factor, nor T. -/
theorem absorb_power {A D c β γ H₀ : ℝ} (hA : 1 ≤ A) (hD : 0 < D) (hc : 0 < c)
    (hγ : 0 < γ) (hg : γ < β) (hH₀ : 1 ≤ H₀) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (F : ℝ → ℝ≥0∞) (T : ℝ), 1 ≤ T →
      (∀ x y, 1 ≤ x → x ≤ y → F x ≤ F y) →
      (∃ (L : ℝ) (m : ℕ), 0 ≤ L ∧ ∀ x, 1 ≤ x → F x ≤ ENNReal.ofReal (L * x^m)) →
      (∀ x, H₀ ≤ x → F x ≤ ENNReal.ofReal (A * T * Real.exp (A * x^γ)) + tail F A D c β x) →
      ∀ x, 1 ≤ x → F x ≤ ENNReal.ofReal (C * T * Real.exp (C * x^γ)) := by
  have a0 : 0 < A := by linarith
  obtain ⟨T₀,ht⟩ := tail_cutoff a0 hD hc (hγ.trans hg) hg A
  let H := max T₀ H₀
  have hh : 1 ≤ H := hH₀.trans (le_max_right _ _)
  let C := max (2*A+1) (A * H^γ)
  have hC : 2*A + 1 ≤ C := le_max_left _ _
  refine ⟨C,by linarith,fun F T hT hm ⟨L,m,hL,hp⟩ hr => ?_⟩
  let bound := fun K : ℝ => ∀ x, H ≤ x → F x ≤ ENNReal.ofReal (K * Real.exp (A * x^γ))
  have step : ∀ K, 0 ≤ K → bound K → bound (A*T + K/2) := by
    intro K hK ih x hx
    have hx1 := hh.trans hx
    have e : 1 ≤ Real.exp (A * x^γ) := Real.one_le_exp_iff.mpr (by positivity)
    have hs := ht F x K ((le_max_left T₀ H₀).trans hx) hK (fun y hy => ih y (hx.trans hy))
    refine (hr x ((le_max_right T₀ H₀).trans hx)).trans ((add_le_add le_rfl hs).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  have reduce : ∀ j : ℕ, bound (2*(A*T) + 2^j) → bound (2*(A*T) + 1) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hb
      apply ih
      convert step _ (by positivity) hb using 1
      rw [pow_succ]; ring
  obtain ⟨R,hR,hpow⟩ := power_exp a0 hγ m
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (L*R) (by norm_num : (1:ℝ) < 2)
  have hu : bound (2*(A*T) + 1) := by
    refine reduce j fun x hx => (hp x (hh.trans hx)).trans (ENNReal.ofReal_le_ofReal ?_)
    calc L * x^m ≤ L * (R * Real.exp (A * x^γ)) :=
          mul_le_mul_of_nonneg_left (hpow x (hh.trans hx)) hL
      _ = L * R * Real.exp (A * x^γ) := by ring
      _ ≤ (2*(A*T) + 2^j) * Real.exp (A * x^γ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          have : 0 < A * T := by positivity
          linarith
  intro x hx
  refine (hm x _ hx (le_max_left x H)).trans ((hu _ (le_max_right x H)).trans ?_)
  refine ENNReal.ofReal_le_ofReal (mul_le_mul ?_ (Real.exp_le_exp.2 ?_) (Real.exp_nonneg _)
    (by positivity))
  · nlinarith
  rcases le_total H x with h | h
  · rw [max_eq_left h]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · rw [max_eq_right h]
    exact (show A * H^γ ≤ C from le_max_right _ _).trans
      (le_mul_of_one_le_right (by linarith) (Real.one_le_rpow hx hγ.le))

end TetrominoDeposition.Cell.FixedCount
