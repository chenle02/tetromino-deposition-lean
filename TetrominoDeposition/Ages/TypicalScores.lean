/-
Le Chen. The quantile sum and a typical score for either nearby tilt. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.QuantileLower
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Ages.Diagram

variable {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω)
  {a c C u p l δ η r H w v : ℝ}

/-- Join each sign across p and r−p. The lower estimate at r−p gives
an upper estimate at p from the two higher quantiles at r. -/
lemma centreQuant_sum_bound (hk : X.KernelInput) (hq : X.Quantiles a)
    (hb : X.ScoreBounds a c C) (ht : X.TestAt η u r l H)
    (hu : |u| ≤ a) (hl : l ∈ Ioc 0 1) (hH : 0 < H)
    (hδ : δ ∈ Ioo 0 1) (hd : 9*δ < 1) (hη : η < δ^4)
    (hj : ∀ w : ℝ, |w| ≤ a+1 → ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → p+q ≤ r →
      X.centreQuant u p w δ + X.centreQuant u q w δ ≤ X.centreQuant u (p+q) w (δ^2))
    (p : ℝ) (hp : p ∈ Icc 0 r) :
    |X.centreQuant u p (u+l) δ + X.centreQuant u p (u-l) δ| ≤ 3 * (H/δ) := by
  obtain ⟨hp', hm'⟩ := quantile_slopes hu hl
  have hq' : r-p ∈ Icc 0 r := ⟨sub_nonneg.mpr hp.2, sub_le_self _ hp.1⟩
  have he : p+(r-p) = r := by linarith
  have h₁ := hj _ hp' p (r-p) hp.1 hq'.1 he.le
  have h₂ := hj _ hm' p (r-p) hp.1 hq'.1 he.le
  rw [he] at h₁ h₂
  have hd' : 3*δ < 1 := by linarith only [hd, hδ.1]
  have hx := X.centreQuant_sum_lower hk hq hb ht hu hl hp hH hδ hd'
  have hy := X.centreQuant_sum_lower hk hq hb ht hu hl hq' hH hδ hd'
  have hz := X.centreQuant_sum_upper hk hq ht (hp.1.trans hp.2) hu hl hδ hη
  have hle : H ≤ H/δ := (le_div_iff₀ hδ.1).mpr (mul_le_of_le_one_right hH.le hδ.2.le)
  rw [abs_le]
  constructor <;> linarith only [hx, hy, hz, h₁, h₂, hH, hle]

/-- The upper bound for the opposite tilt and the central first moment
prevent a large downward fluctuation of the chosen tilt. -/
lemma typical_one (hq : X.Quantiles a) (ht : X.TestAt η u r l H)
    (hw : |w| ≤ a+1) (hv : |v| ≤ a+1) (hp : p ∈ Icc 0 r) (hH : 0 < H)
    (hδ : δ ∈ Ioo 0 1) (hi : Integrable (X.score 0 p u 0) X.law)
    (hsum : |X.centreQuant u p w δ + X.centreQuant u p v δ| ≤ 3 * (H/δ))
    (hmid : ∀ᵐ ω ∂X.law, 2 * X.score 0 p u 0 ω ≤ X.score 0 p w 0 ω + X.score 0 p v 0 ω) :
    X.law.real {ω | 5 * (H/δ) <
      |X.score 0 p w 0 ω - p * X.speed u - X.centreQuant u p w δ|} ≤ 3*δ := by
  let A := {ω | X.centreQuant u p w δ < X.score 0 p w 0 ω - p * X.speed u}
  let B := {ω | X.centreQuant u p v δ < X.score 0 p v 0 ω - p * X.speed u}
  let E := {ω | H/δ ≤ |X.score 0 p u 0 ω - p * X.speed u|}
  have hab : X.law.real (A ∪ B) ≤ δ + δ :=
    (measureReal_union_le _ _).trans (add_le_add
      (X.centreQuant_upper hq hw hδ hp.1 u) (X.centreQuant_upper hq hv hδ hp.1 u))
  have ht' : X.law.real (A ∪ B ∪ E) ≤ δ + δ + δ :=
    (measureReal_union_le _ _).trans (add_le_add hab (X.test_central_tail ht hp hi hH hδ.1))
  refine le_trans ?_ (ht'.trans (show δ+δ+δ ≤ 3*δ by linarith))
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hmid] with ω hω
  intro h
  by_contra he
  simp only [A, B, E, mem_union, mem_ofPred_eq, not_or, not_lt, not_le] at he
  apply (not_lt_of_ge (abs_le.mpr ?_)) h
  constructor <;> linarith only [hω, he.1.1, he.1.2, (abs_lt.mp he.2).1,
    (abs_le.mp hsum).2, div_pos hH hδ.1]

lemma typical_score (hk : X.KernelInput) (hq : X.Quantiles a)
    (hb : X.ScoreBounds a c C) (ht : X.TestAt η u r l H)
    (hu : |u| ≤ a) (hl : l ∈ Ioc 0 1) (hp : p ∈ Icc 0 r) (hH : 0 < H)
    (hδ : δ ∈ Ioo 0 1) (hw : w = u+l ∨ w = u-l)
    (hsum : |X.centreQuant u p (u+l) δ + X.centreQuant u p (u-l) δ| ≤ 3 * (H/δ)) :
    X.law.real {ω | 5 * (H/δ) <
      |X.score 0 p w 0 ω - p * X.speed u - X.centreQuant u p w δ|} ≤ 3*δ := by
  obtain ⟨hp', hm'⟩ := quantile_slopes hu hl
  have hi := ((hb.1 u (by linarith only [hu])).1 p hp.1).1
  have hm : ∀ᵐ ω ∂X.law, 2 * X.score 0 p u 0 ω ≤
      X.score 0 p (u+l) 0 ω + X.score 0 p (u-l) 0 ω := by
    filter_upwards [hk.1] with ω hω
    exact score_midpoint (X := X) hω.1 hω.2 0 p u l 0
  rcases hw with rfl | rfl
  · exact X.typical_one hq ht hp' hm' hp hH hδ hi hsum hm
  · refine X.typical_one hq ht hm' hp' hp hH hδ hi ?_ ?_
    · rw [add_comm]; exact hsum
    · filter_upwards [hm] with ω hω
      rw [add_comm]
      exact hω

end TetrominoDeposition.Ages.Diagram
