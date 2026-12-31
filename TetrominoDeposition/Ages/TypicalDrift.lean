/-
Le Chen. A common drift from the two quantile joining inequalities. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.TypicalJoin
public import TetrominoDeposition.Ages.DriftCentring
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ages.Diagram

variable {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω)
  {a c C u l δ η r H : ℝ}

/-- Only the two indicated tail levels are needed for joining. -/
lemma typical_drift (hk : X.KernelInput) (hq : X.Quantiles a)
    (hb : X.ScoreBounds a c C) (ht : X.TestAt η u r l H)
    (hu : |u| ≤ a) (hl : l ∈ Ioc 0 1) (hr : 0 < r) (hH : 0 < H)
    (hδ : δ ∈ Ioo 0 1) (hd : 9*δ < 1) (hη : η < δ^4)
    (hj : ∀ w : ℝ, |w| ≤ a+1 → ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → p+q ≤ r →
      X.centreQuant u p w δ + X.centreQuant u q w δ ≤ X.centreQuant u (p+q) w (δ^2))
    (hj' : ∀ w : ℝ, |w| ≤ a+1 → ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → p+q ≤ r →
      X.centreQuant u p w (1-4*δ) + X.centreQuant u q w (1-4*δ) ≤
        X.centreQuant u (p+q) w ((1-4*δ)^2)) :
    let ξ := (X.centreQuant u r (u+l) δ - X.centreQuant u r (u-l) δ) / (2*l*r)
    (X.centreQuant u r (u+l) δ = X.centreQuant u r (u-l) δ → ξ = 0) ∧
    ∀ p ∈ Icc 0 r, |X.centreQuant u p (u+l) δ - l*ξ*p| ≤ 60 * (H/δ) ∧
      |X.centreQuant u p (u-l) δ + l*ξ*p| ≤ 60 * (H/δ) := by
  obtain ⟨hp', hm'⟩ := quantile_slopes hu hl
  have hs := X.centreQuant_sum_bound hk hq hb ht hu hl hH hδ hd hη hj
  have hs' (p : ℝ) (hp : p ∈ Icc 0 r) :
      |X.centreQuant u p (u+l) δ + X.centreQuant u p (u-l) δ| ≤ 10 * (H/δ) :=
    (hs p hp).trans (by linarith only [div_pos hH hδ.1])
  have tail (w : ℝ) (hw : w = u+l ∨ w = u-l) (p : ℝ) (hp : p ∈ Icc 0 r) :=
    X.typical_score hk hq hb ht hu hl hp hH hδ hw (hs p hp)
  have h := drift_centring (qp := fun p => X.centreQuant u p (u+l) δ)
    (qm := fun p => X.centreQuant u p (u-l) δ) hr hl.1 hs'
    (X.typical_join hq hp' hδ hd (tail _ (Or.inl rfl)) hj')
    (X.typical_join hq hm' hδ hd (tail _ (Or.inr rfl)) hj')
    (X.centreQuant_bounded hq hp' hδ hr.le u)
    (X.centreQuant_bounded hq hm' hδ hr.le u)
  simpa only [← mul_assoc, show (6:ℝ) * 10 = 60 by norm_num] using h

end TetrominoDeposition.Ages.Diagram
