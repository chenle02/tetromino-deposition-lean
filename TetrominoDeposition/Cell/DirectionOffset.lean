module

public import TetrominoDeposition.Cell.DirectionBudget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Cell.Direction

open Graphical Shells.Variables

variable {C c A η b h : ℝ} {i y z : ℤ} {p : Budget C c A η}

/-- Conditions on a deterministic slope and displaced output. -/
structure Offset (p : Budget C c A η) (b h : ℝ) (y : ℤ) : Prop where
  slope : |h| = p.J / b
  lower : p.J * (10*p.D) * b ≤ h*y
  upper : h*y ≤ p.J * (10*p.D+1) * b

def site (p : Budget C c A η) (b : ℝ) : ℤ := ⌈10*p.D*b^2⌉

lemma plus (p : Budget C c A η) (hb : 1 ≤ b) : Offset p b (p.J/b) (site p b) := by
  have hj := p.jp
  have hp := zero_lt_one.trans_le hb
  have hm : 0 < p.J/b := div_pos hj hp
  refine ⟨abs_of_pos hm,?_,?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (Int.le_ceil (10*p.D*b^2)) hm.le)
    exact le_of_eq (by field_simp)
  have hh : (site p b:ℝ) ≤ (10*p.D+1)*b^2 := by
    unfold site
    nlinarith [Int.ceil_lt_add_one (10*p.D*b^2)]
  exact (mul_le_mul_of_nonneg_left hh hm.le).trans_eq (by field_simp)

lemma minus (p : Budget C c A η) (hb : 1 ≤ b) : Offset p b (-(p.J/b)) (-(site p b)) := by
  have h := plus p hb
  exact ⟨by rw [abs_neg,h.slope],by simpa using h.lower,by simpa using h.upper⟩

lemma Offset.pos (h₀ : Offset p b h y) (hb : 0 < b) : 0 < h*y := by
  have hd := p.dp
  have hj := p.jp
  exact lt_of_lt_of_le (by positivity) h₀.lower

lemma Offset.control (h₀ : Offset p b h y) (hb : 0 < b)
    (hi : |(i:ℝ) - y| ≤ 4*p.D*b^2) (hz : |(z:ℝ) - 0| ≤ 4*p.D*b^2) :
    (4*p.D*b)/4 ≤ h*((i:ℝ)-z) ∧ h*((i:ℝ)-z) ≤ p.loss*b := by
  have h₁ (x : ℝ) (hx : |x| ≤ 4*p.D*b^2) : |h*x| ≤ p.J*(4*p.D)*b := by
    rw [abs_mul, h₀.slope]
    exact (mul_le_mul_of_nonneg_left hx (div_pos p.jp hb).le).trans_eq (by field_simp)
  have g := abs_le.mp (h₁ _ hi)
  have f := abs_le.mp (h₁ _ hz)
  simp only [mul_sub,sub_zero] at g f
  rw [mul_sub]
  constructor
  · have ht := mul_le_mul_of_nonneg_right p.J4.le (mul_pos p.dp hb).le
    linarith [h₀.lower,mul_pos p.dp hb]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right p.H (p.J*(18*p.D+1))) hb.le)
    linarith [h₀.upper]

lemma Offset.width (h₀ : Offset p b h y) (hb : 0 < b) {w : ℝ}
    (hw : 4*p.D*b/4 ≤ |h| * w) : p.D/p.J * b^2 ≤ w := by
  rw [h₀.slope] at hw
  refine le_of_mul_le_mul_left ?_ (div_pos p.jp hb)
  exact le_trans (le_of_eq (by have := p.jp; field_simp)) hw

end TetrominoDeposition.Cell.Direction
