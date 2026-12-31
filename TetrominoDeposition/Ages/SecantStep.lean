/-
Le Chen. A quantitative difference of adjacent secant slopes. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.SecantLevels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ages.Diagram

variable {K : ℝ → ℝ} {U D γ r x y w z L : ℝ}

/-- The Hölder estimate turns a difference in derivative levels
into a lower bound on the length of a subinterval. -/
lemma secant_length (hD : 0 < D) (hγ : 0 < γ) (hr : 0 < r) (hxy : x < y)
    (he : r/8 ≤ deriv K y - deriv K x)
    (hb : |deriv K y - deriv K x| ≤ D * |y-x|^γ) :
    (r/(8*D))^γ⁻¹ ≤ y-x := by
  rw [abs_of_pos (sub_pos.mpr hxy)] at hb
  rw [Real.rpow_inv_le_iff_of_pos (by positivity) (sub_nonneg.mpr hxy.le) hγ,
    div_mul_eq_div_div]
  exact (div_le_iff₀' hD).mpr (he.trans ((le_abs_self _).trans hb))

/-- On the right secant use the tangent at y up to w, then the
larger tangent at w. The length z−y is at most one. -/
lemma secant_split (hr : 0 < r) (hL : 0 ≤ L) (hxy : x < y)
    (hyw : y < w) (hwz : w < z) (hyz : z-y ≤ 1)
    (hl : L ≤ y-x) (hh : L ≤ z-w)
    (h₁ : (K y-K x)/(y-x) ≤ 3*r/4)
    (h₂ : 3*r/4 ≤ (K w-K y)/(w-y))
    (h₃ : 7*r/8 ≤ (K z-K w)/(z-w)) :
    L * (r/8 * L) ≤ min (y-x) (z-y) * ((K z-K y)/(z-y) - (K y-K x)/(y-x)) := by
  have hp : 0 ≤ r/8 := by positivity
  have hb := (mul_le_of_le_one_right (mul_nonneg hp hL) hyz).trans
    (mul_le_mul_of_nonneg_left hh hp)
  have ha : 3*r/4 + r/8 * L ≤ (K z-K y)/(z-y) := by
    rw [le_div_iff₀ (sub_pos.mpr (hyw.trans hwz))]
    linarith only [hb,(le_div_iff₀ (sub_pos.mpr hyw)).mp h₂,(le_div_iff₀ (sub_pos.mpr hwz)).mp h₃]
  exact mul_le_mul (le_min hl (hh.trans (sub_le_sub_left hyw.le _)))
    (by linarith only [ha,h₁]) (mul_nonneg hp hL)
    (le_min (sub_nonneg.mpr hxy.le) (sub_nonneg.mpr (hyw.trans hwz).le))

lemma secant_step (hv : ConvexOn ℝ (Icc 0 U) K)
    (hd : ∀ t ∈ Icc 0 U, DifferentiableAt ℝ K t)
    (hb : ∀ t ∈ Icc 0 U, ∀ s ∈ Icc 0 U, |deriv K t-deriv K s| ≤ D * |t-s|^γ)
    (hU : U ≤ 1) (hD : 0 < D) (hγ : 0 < γ) (hr : 0 < r)
    (hx : 0 < x) (hxy : x < y) (hyw : y < w) (hwz : w < z) (hz : z ≤ U)
    (h₁ : deriv K x = r/2) (h₂ : deriv K y = 3*r/4)
    (h₃ : deriv K w = 7*r/8) (h₄ : deriv K z = r) :
    let L := (r/(8*D))^γ⁻¹
    L * (r/8 * L) ≤ min (y-x) (z-y) * ((K z-K y)/(z-y) - (K y-K x)/(y-x)) := by
  have mx : x ∈ Icc 0 U := ⟨hx.le,((hxy.trans hyw).trans hwz).le.trans hz⟩
  have my : y ∈ Icc 0 U := ⟨(hx.trans hxy).le,(hyw.trans hwz).le.trans hz⟩
  have mw : w ∈ Icc 0 U := ⟨(hx.trans (hxy.trans hyw)).le,hwz.le.trans hz⟩
  have mz : z ∈ Icc 0 U := ⟨mw.1.trans hwz.le,hz⟩
  have hl := secant_length hD hγ hr hxy (by linarith only [h₁,h₂,hr]) (hb y my x mx)
  have hh := secant_length hD hγ hr hwz (by linarith only [h₃,h₄]) (hb z mz w mw)
  have ha := hv.slope_le_deriv mx my hxy (hd y my)
  have hc := hv.deriv_le_slope my mw hyw (hd y my)
  have he := hv.deriv_le_slope mw mz hwz (hd w mw)
  rw [slope_def_field,h₂] at ha hc
  rw [slope_def_field,h₃] at he
  exact secant_split hr (by positivity) hxy hyw hwz
    ((sub_le_self z my.1).trans (hz.trans hU)) hl hh ha hc he

end TetrominoDeposition.Ages.Diagram
