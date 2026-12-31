/-
Le Chen. T:sh-order, I4a, following SQ1 Q4. Deterministic packing estimates for the ratio
argument, Chapter 20. Adapted from Ages/RatioGain and RatioHalf. F, f and V stand for absolute
deviation, deficit and variance. The estimates here assume the joining bound. Adapted from
Sh/Scales/Packing.lean for the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.Improve
public import TetrominoDeposition.Sh.UprightScales.Linear
public import TetrominoDeposition.Ages.RatioPlateau
public import TetrominoDeposition.Ages.RatioSquare
public import TetrominoDeposition.Ages.RatioShort
public import TetrominoDeposition.Ages.RatioIterate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh.UprightScales

open Graphical

namespace Scalar

open Ages.Diagram

variable {F H f V : ℝ → ℝ} {D R K t s m l : ℝ}

lemma small_gain (hK : 1 ≤ K) (hD : 2 ≤ D)
    (ht : 1 ≤ t) (hm : 1 ≤ m) (hl : D^2*m*t ≤ l) (hb : 0 < H t)
    (hmp : 1 ≤ H (m*t)) (hlin : H (m*t) ≤ (1+4*K)*(m*t/t)*H t)
    (hv : ∀ x : ℝ, 1 ≤ x → ∀ p ∈ Icc (0 : ℝ) x, V p ≤ (K*H x)^2)
    (hjoin : ∀ p r : ℝ, 0 ≤ p → 0 ≤ r → ∀ n : ℕ,
      F (n*p+r) ≤ 2*Real.sqrt (n*V p+V r) + 2*(n*f p+f r - f (n*p+r)))
    {e : ℝ} (hdrop : ∀ (n : ℕ) (r : ℝ), 0 ≤ r → r ≤ m*t → l = n*(m*t)+r →
      n*f (m*t)+f r - f l ≤ e*(l/t)*H t) :
    F l ≤ (4*(K*(1+4*K))/D + 2*e)*(l/t)*H t := by
  have ht₀ := zero_lt_one.trans_le ht
  have hm₀ := zero_lt_one.trans_le hm
  have hD₀ := zero_lt_two.trans_le hD
  have hK₀ := zero_lt_one.trans_le hK
  have hmt := one_le_mul_of_one_le_of_one_le hm ht
  have hpos := mul_pos hm₀ ht₀
  obtain ⟨n,r,hr,hr',hel,hn⟩ := ratio_remainder hpos ((by positivity : 0 ≤ D^2*m*t).trans hl)
  rw [mul_div_cancel_right₀ _ ht₀.ne'] at hlin
  have hv' (p : ℝ) (hp : p ∈ Icc 0 (m*t)) :
      V p ≤ (K*(1+4*K)*m*H t)^2 := by
    have hmp' := zero_lt_one.trans_le hmp
    have hh := hv _ hmt p hp
    exact hh.trans (pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left hlin hK₀.le).trans_eq (by ring)) 2)
  have hsq := ratio_square hD (by positivity : 0 < K*(1+4*K)) hm ht₀ hb hl hn
    (hv' _ ⟨hpos.le,le_rfl⟩) (hv' r ⟨hr,hr'⟩)
  have hcost := hjoin _ _ hpos.le hr n
  rw [← hel] at hcost
  have hmean := hdrop n r hr hr' hel
  rw [div_eq_mul_inv _ D] at hsq ⊢
  linarith only [hcost, hsq, hmean]

lemma saved_power (hK : 1 ≤ K)
    (hb : ∀ x, 1 ≤ x → IsLUB ((fun y : ℝ => (1+F y)*(x/y)^(1/8:ℝ)) '' Icc 1 x) (H x))
    (hH : ∀ x, 1 ≤ x → 1 ≤ H x) (hn : ∀ x, 0 ≤ x → 0 ≤ F x)
    (hu : ∀ t : ℝ, 1 ≤ t → ∀ x : ℝ, 0 ≤ x → F x ≤ 2*K*(1+x/t)*H t)
    (hfn : ∀ x, 0 ≤ x → 0 ≤ f x)
    (hadd : ∀ p r, 0 ≤ p → 0 ≤ r → f (p+r) ≤ f p + f r)
    (hshort : ∀ t : ℝ, 1 ≤ t → ∀ x : ℝ, 0 ≤ x → f x ≤ K*(1+x/t)*H t)
    (hv : ∀ x : ℝ, 1 ≤ x → ∀ p ∈ Icc (0 : ℝ) x, V p ≤ (K*H x)^2)
    (hjoin : ∀ p r : ℝ, 0 ≤ p → 0 ≤ r → ∀ n : ℕ,
      F (n*p+r) ≤ 2*Real.sqrt (n*V p+V r) + 2*(n*f p+f r - f (n*p+r))) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∀ t T : ℝ, 1 ≤ t → t ≤ T →
      H T / H t ≤ 2*(1+4*K)*(T/t)^(1-ζ) := by
  have hK' := zero_lt_one.trans_le hK
  have hK'' : 1 ≤ 1+4*K := le_add_of_nonneg_right (by positivity)
  have hlin := linear hK' hb hH hn hu
  obtain ⟨ε,he,D₀,hD₀,hi⟩ := improve hK'' hb hH hlin
  let D := max D₀ ((4*(K*(1+4*K))+8*K)/(ε/2))
  have hD : 2 ≤ D := hD₀.trans (le_max_left _ _)
  have hd := zero_lt_two.trans_le hD
  have he' : 4*(K*(1+4*K))/D+2*(ε/4+4*K/D) ≤ ε := by
    have h₁ : (4*(K*(1+4*K))+8*K)/(ε/2) ≤ D := le_max_right _ _
    have h₂ := (div_le_iff₀ hd).mpr ((div_le_iff₀' (half_pos he)).mp h₁)
    simp only [div_eq_mul_inv] at h₂ ⊢
    linarith only [h₂]
  obtain ⟨U,hU,hp⟩ := ratio_plateau hK (by positivity : 0 < ε/4) hD
  obtain ⟨R,hR,hhalf⟩ := hi D (le_max_left _ _) U hU
  obtain ⟨ζ,_,hζ,_,hiter⟩ := ratio_iterate hK'' hR
  suffices hg : ∀ t : ℝ, 1 ≤ t → H (R*t) ≤ R*H t/2 from
    ⟨ζ,hζ,fun t T ht htT => (hiter H hlin hg t T ht htT (zero_lt_one.trans_le (hH t ht))).1⟩
  apply hhalf
  intro t ht
  have ht₀ := zero_lt_one.trans_le ht
  have hB := zero_lt_one.trans_le (hH t ht)
  obtain ⟨m,hm,hm',hl⟩ := hp f ht₀ hB hfn hadd (hshort t ht)
  refine ⟨m,hm,hm',?_⟩
  intro l hl₁ hl₂
  have hm₀ := zero_lt_one.trans_le hm
  have hl₀ := lt_of_lt_of_le (by positivity) hl₁
  have hm'₁ := one_le_mul_of_one_le_of_one_le hm ht
  exact (small_gain hK hD ht hm hl₁ hB (hH _ hm'₁)
    (hlin t (m*t) ht (le_mul_of_one_le_left ht₀.le hm)) hv hjoin (hl l hl₁ hl₂)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he' (by positivity)) hB.le)

end Scalar

end TetrominoDeposition.Sh.UprightScales
