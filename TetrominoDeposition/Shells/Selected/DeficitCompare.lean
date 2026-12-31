/-
Le Chen. Recover the mean deficit from the product bound and absolute deviation. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.DeficitLinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → ℝ} {B c θ y : ℝ} {m : ℕ}

lemma deficit_compare (hi : Integrable X P) (hb : 0 < B) (hc : 0 < c) (hθ : 0 < θ)
    (hm : 1 ≤ m) (hd : c*B ≤ (∫ ω, |X ω - (∫ w, X w ∂P)| ∂P))
    (he : Integrable (fun ω => Real.exp (θ/B*(X ω-y))) P)
    (hp : mgf (fun ω => X ω-y) P (θ/B) ^ m ≤ m*(c^2*θ^2/64)) :
    (c^2*θ^2/64)/((1+c*θ/8)*θ)*B ≤ y - (∫ ω, X ω ∂P) := by
  let q := c*θ/8
  let a := θ/B
  have hq : 0 < q := by unfold q; positivity
  have ha : 0 < a := div_pos hθ hb
  have heq : a*B = θ := div_mul_cancel₀ _ hb.ne'
  have h₁ : mgf (fun ω => X ω-y) P a ≤ 1+c^2*θ^2/64 := by
    have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
    have hn : -1 ≤ mgf (fun ω => X ω-y) P a :=
      (neg_nonpos.mpr zero_le_one).trans mgf_nonneg
    have hu := (one_add_mul_sub_le_pow hn m).trans hp
    apply le_of_mul_le_mul_left _ hm'
    linarith only [hu]
  have hx : Integrable (fun ω => X ω-y) P := hi.sub (integrable_const _)
  have h₂ := (deficit_linear (q := q) hx ha.le he).trans h₁
  rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul] at h₂
  have h₃ := mul_le_mul_of_nonneg_left (hd.trans (deficit_mad hi y)) (mul_pos hq ha).le
  have h₄ : q*a*(c*B) = c^2*θ^2/8 := by
    unfold q
    rw [show c*θ/8*a*(c*B) = c^2*θ*(a*B)/8 by ring,heq]
    ring
  rw [h₄] at h₃
  have hm' : c^2*θ^2/64 ≤ (1+q)*a*(y - (∫ ω, X ω ∂P)) := by
    have h₅ : q^2 = c^2*θ^2/64 := by unfold q; ring
    linarith only [h₂,h₃,h₅]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right hm' hb.le).trans_eq ?_
  change _ = _ * ((1+q)*θ)
  rw [← heq]
  ring

end TetrominoDeposition.Shells.Selected
