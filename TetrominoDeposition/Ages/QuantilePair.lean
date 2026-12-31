/-
Le Chen. Positive association controls the sum of two upper quantiles. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.QuantileBasic
public import TetrominoDeposition.Ages.ClockInput
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Ages.Diagram

variable {a u l δ η r H : ℝ}

lemma quantile_slopes (hu : |u| ≤ a) (hl : l ∈ Ioc 0 1) :
    |u+l| ≤ a+1 ∧ |u-l| ≤ a+1 := by
  rw [abs_le, abs_le]
  constructor <;> constructor <;> linarith only [abs_le.mp hu, hl.1, hl.2]

lemma quantile_square (hδ : δ ∈ Ioo 0 1) : δ^2 ∈ Ioo (0:ℝ) 1 :=
  ⟨pow_pos hδ.1 _, pow_lt_one₀ hδ.1.le hδ.2 two_ne_zero⟩

variable {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω)

/-- If the sum exceeds H, lower both uncentred thresholds by half of the
excess. Association makes their simultaneous exceedance too likely. -/
lemma centreQuant_sum_upper (hk : X.KernelInput) (hq : X.Quantiles a)
    (ht : X.TestAt η u r l H) (hr : 0 ≤ r) (hu : |u| ≤ a) (hl : l ∈ Ioc 0 1)
    (hδ : δ ∈ Ioo 0 1) (hη : η < δ^4) :
    X.centreQuant u r (u+l) (δ^2) + X.centreQuant u r (u-l) (δ^2) ≤ H := by
  obtain ⟨hp, hm⟩ := quantile_slopes hu hl
  have hd := quantile_square hδ
  unfold centreQuant
  by_contra! h
  let e := (X.topQuant r (u+l) (δ^2) + X.topQuant r (u-l) (δ^2) - 2*r*X.speed u - H) / 2
  have he : 0 < e := by unfold e; linarith only [h]
  let s := X.topQuant r (u+l) (δ^2) - e
  let t := X.topQuant r (u-l) (δ^2) - e
  have hs := X.topQuant_strict hq hp hd hr (s := s) (sub_lt_self _ he)
  have ht' := X.topQuant_strict hq hm hd hr (s := t) (sub_lt_self _ he)
  have hprob : δ^4 < X.law.real
      {ω | s < X.score 0 r (u+l) 0 ω ∧ t < X.score 0 r (u-l) 0 ω} := by
    rw [show δ^4 = δ^2 * δ^2 by ring]
    exact ((mul_lt_mul_of_pos_right hs hd.1).trans
      (mul_lt_mul_of_pos_left ht' (hd.1.trans hs))).trans_le (hk.2.2.2 r hr _ _ _ _)
  apply (hη.trans hprob).not_ge
  refine (measureReal_mono ?_).trans ht.2.2.2
  rintro ω ⟨h₁, h₂⟩
  change H < X.score 0 r (u+l) 0 ω + X.score 0 r (u-l) 0 ω - 2*r*X.speed u
  have hs' : s + t - 2*r*X.speed u = H := by unfold s t e; ring
  linarith only [h₁, h₂, hs']

end TetrominoDeposition.Ages.Diagram
