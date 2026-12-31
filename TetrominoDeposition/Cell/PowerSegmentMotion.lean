/-
Le Chen. L:power-segment, the deterministic step (Chapter 15): the three straight scores and
the flatness of the earlier profile confine every maximizing cut. No probability here.
-/
module

public import TetrominoDeposition.Cell.PowerSegmentTarget

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Cell

open Graphical Traced

namespace Traced

variable {n : Counts} {B : Bits} {t r : Time} {i : ℤ} {v κ h ε δ C₀ : ℝ}

/-- The comparison of Chapter 15. Suppose that on the last r units
(a) the flat height dominates every passage followed from the earlier profile,
(b) every start is within C₀ r of i,
(c) some start z₀ earns at least v r − ε r,
(d) every passage value q from z has q + h |z − i| ≤ r (v + κ + ε),
(e) the earlier profile varies by at most ε r within C₀ r of i,
with κ ≤ δ h / 16, ε = δ h / 100 and 0 < h ≤ 1. Then no maximizing cut strays:
Q ≥ v r − 3 ε r from (a), (c), (e), and Q + h |Z| ≤ r (v + κ + ε) from (d). -/
theorem not_strayed (hδ : 0 < δ) (hh : 0 < h) (hh1 : h ≤ 1) (hκ : κ ≤ δ * h / 16)
    (hε : ε = δ * h / 100)
    (ha : ∀ z q : ℤ, passage n (marks B) (t-r) t z i = (q : WithBot ℤ) →
      flow realStep n (marks B) 0 (initialLine 0) (t-r) z + q ≤
        flow realStep n (marks B) 0 (initialLine 0) t i)
    (hb : ∀ z q : ℤ, passage n (marks B) (t-r) t z i = (q : WithBot ℤ) → |(z:ℝ) - i| ≤ C₀ * r)
    (hc : ∃ z₀ q₀ : ℤ, passage n (marks B) (t-r) t z₀ i = (q₀ : WithBot ℤ) ∧
      v * r - ε * r ≤ q₀)
    (hd : ∀ z q : ℤ, passage n (marks B) (t-r) t z i = (q : WithBot ℤ) →
      (q:ℝ) + h * |(z:ℝ) - i| ≤ r * (v + κ + ε))
    (he : ∀ z : ℤ, |(z:ℝ) - i| ≤ C₀ * r →
      |flow realStep n (marks B) 0 (initialLine 0) (t-r) z -
        flow realStep n (marks B) 0 (initialLine 0) (t-r) i| ≤ ε * r) :
    ¬ Strayed n B v t r i δ := by
  rintro ⟨z, q, hq, hH, hbad⟩
  obtain ⟨z₀, q₀, hq₀, hw⟩ := hc
  have hr : (0:ℝ) ≤ r := NNReal.coe_nonneg r
  have hε0 : 0 < ε := by rw [hε]; positivity
  -- Q ≥ v r − 3 ε r
  have h1 := ha z₀ q₀ hq₀
  have h2 := abs_le.mp (he z (hb z q hq))
  have h3 := abs_le.mp (he z₀ (hb z₀ q₀ hq₀))
  have hlow : v * r - 3 * (ε * r) ≤ q := by linarith
  -- Q + h |Z| ≤ r (v + κ + ε)
  have hup := hd z q hq
  have hZ : h * |(z:ℝ) - i| ≤ r * (κ + 4 * ε) := by nlinarith
  have hκε : κ + 4 * ε ≤ δ * h * (41/400) := by rw [hε]; linarith
  have hZ' : |(z:ℝ) - i| ≤ δ * r := by
    have : h * |(z:ℝ) - i| ≤ h * (δ * r) := by
      calc h * |(z:ℝ) - i| ≤ r * (κ + 4 * ε) := hZ
        _ ≤ r * (δ * h * (41/400)) := mul_le_mul_of_nonneg_left hκε hr
        _ ≤ h * (δ * r) := by nlinarith [mul_nonneg (mul_nonneg hδ.le hh.le) hr]
    exact le_of_mul_le_mul_left this hh
  have hQ : |(q:ℝ) - v * r| ≤ δ * r := by
    have hδr : 0 ≤ δ * r := mul_nonneg hδ.le hr
    have e3 : 3 * (ε * r) ≤ δ * r := by
      rw [hε]; nlinarith [mul_nonneg hδr hh.le, mul_nonneg hδr (sub_nonneg.mpr hh1)]
    have e4 : r * (κ + ε) ≤ δ * r := by
      have : κ + ε ≤ δ * h * (29/400) := by rw [hε]; linarith
      calc r * (κ + ε) ≤ r * (δ * h * (29/400)) := mul_le_mul_of_nonneg_left this hr
        _ ≤ δ * r := by nlinarith [mul_nonneg hδr hh.le, mul_nonneg hδr (sub_nonneg.mpr hh1)]
    have hup' : (q:ℝ) ≤ r * (v + κ + ε) := by
      have := mul_nonneg hh.le (abs_nonneg ((z:ℝ) - i)); linarith
    rw [abs_le]; constructor <;> nlinarith
  rcases hbad with hb1 | hb2
  · exact absurd hZ' (not_le.mpr hb1)
  · exact absurd hQ (not_le.mpr hb2)

end Traced

end TetrominoDeposition.Cell
