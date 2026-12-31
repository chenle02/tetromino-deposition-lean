/-
Le Chen. The cost of both original ends and their replacements. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.EndPieces

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}
variable {l r e : Layer} {s t U : ℝ} {F : ℝ → ℝ}
variable {δ η σ θ K H U G : ℝ}
variable {C gap : ℝ}

lemma stretch_small (ht : 0 < t) (hr : t ≤ radius j) : stretch j t = radius j/t :=
  max_eq_right (((div_le_one (radius_pos j)).mpr hr).trans ((one_le_div ht).mpr hr))

/-- Paying for the upper bound and the growth of the reserve together
still leaves a positive power of the duration. -/
lemma Tuning.short (z : Tuning D σ) (hm : 0 ≤ M) (ht : D.L ≤ t)
    (hh : t ≤ θ*radius j) (hθ : θ ≤ 1) :
    reserve σ M j t^D.k * D.S.B t ≤
      M^D.k*D.S.R*θ^(D.S.a - σ*D.k) * D.S.B (radius j) := by
  have h0 := zero_lt_one.trans_le (D.unit.trans ht)
  have hr := radius_pos j
  have htr := hh.trans (mul_le_of_le_one_left hr.le hθ)
  have hi := div_pos h0 hr
  have h1 := D.phys.contract (D.threshold.trans ht) htr
  have h2 := Real.rpow_le_rpow hi.le ((div_le_iff₀ hr).mpr hh) (sub_nonneg.mpr z.pay.le)
  rw [reserve,stretch_small h0 htr,mul_pow,← Real.rpow_mul_natCast (div_pos hr h0).le]
  refine (mul_le_mul_of_nonneg_left h1 (by positivity :
    0 ≤ M^D.k * (radius j/t)^(σ*(D.k:ℝ)))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h2 (mul_nonneg (pow_nonneg hm _) D.phys.R_pos.le))
    (D.phys.pos _ hr).le)
  rw [Real.rpow_sub hi, ← inv_div (a:=t) (b:=radius j), Real.inv_rpow hi.le]
  apply le_of_eq
  simp only [div_eq_mul_inv]
  ring

def ShortBill (D : Setup) (σ M δ η : ℝ) :=
  ∀ j t, D.L ≤ t → t ≤ (2*D.J+1)*δ*radius j →
    reserve σ M j t^D.k * D.S.B t ≤ η/4*D.S.B (radius j)

lemma Tuning.bill (z : Tuning D σ) (hm : 0 ≤ M) (hη : 0 < η) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ δ, δ ≤ θ → ShortBill D σ M δ η := by
  let x := D.S.a - σ*D.k
  let b := 1+M^D.k*D.S.R
  have hx : 0 < x := sub_pos.mpr z.pay
  have hb : 0 < b := by unfold b; have := D.phys.R_pos; positivity
  have hc := div_pos (by positivity : 0 < η/4) hb
  have hj : 0 < 2*D.J+1 := by linarith [D.shrink]
  let c := min 1 ((η/4/b)^x⁻¹)
  have h0 : 0 < c := lt_min zero_lt_one (by positivity)
  refine ⟨c/(2*D.J+1),div_pos h0 hj,?_⟩
  intro δ hδ j t ht hh
  have hhi := (le_div_iff₀' hj).mp hδ
  refine (z.short hm ht (hh.trans (mul_le_mul_of_nonneg_right hhi (radius_pos j).le))
    (min_le_left _ _)).trans (mul_le_mul_of_nonneg_right ?_ (D.phys.pos _ (radius_pos _)).le)
  have hx' := Real.rpow_le_rpow h0.le (min_le_right _ _) hx.le
  rw [← Real.rpow_mul hc.le,inv_mul_cancel₀ hx.ne',Real.rpow_one] at hx'
  exact (mul_le_mul_of_nonneg_right (by unfold b; linarith : M^D.k*D.S.R ≤ b)
    (Real.rpow_nonneg h0.le x)).trans ((le_div_iff₀' hb).mp hx')

end TetrominoDeposition.Shells.Variables
