/-
Le Chen. Motion test: the deterministic comparison of L:mix-a12, on one
sample. Book, Chapter 19; compare Cell.Traced.not_strayed at one fraction.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace TetrominoDeposition.Mix.LocalMotion

/-- The comparison. `V z` is the earlier profile, `R z q` says that a route of the last `r` units
starts at the site `z` with reward `q`, `T` is the height at the output `y`, and `g` the speed.
(a) no route beats the output; (b) every start is within `C₀ r` of `y`; (c) some route earns at
least `g r - ε r`; (d) every route has `q + h |z - y| ≤ r (g + κ + ε)`; (e) the earlier profile
varies by at most `ε r` within `C₀ r` of `y`. Then every winner moves by at most `δ r` and has
reward within `δ r` of `r g`. -/
theorem winner_near {V : ℤ → ℝ} {R : ℤ → ℝ → Prop} {T r g κ h ε δ C₀ : ℝ} {y : ℤ}
    (hr : 0 ≤ r) (hδ : 0 < δ) (hh : 0 < h) (hh1 : h ≤ 1) (hκ : κ ≤ δ * h / 16)
    (hε : ε = δ * h / 100)
    (ha : ∀ z q, R z q → V z + q ≤ T)
    (hb : ∀ z q, R z q → |(z : ℝ) - y| ≤ C₀ * r)
    (hc : ∃ z q, R z q ∧ g * r - ε * r ≤ q)
    (hd : ∀ z q, R z q → q + h * |(z : ℝ) - y| ≤ r * (g + κ + ε))
    (he : ∀ z : ℤ, |(z : ℝ) - y| ≤ C₀ * r → |V z - V y| ≤ ε * r)
    {z : ℤ} {q : ℝ} (hq : R z q) (hw : q + V z = T) :
    |(z : ℝ) - y| ≤ δ * r ∧ |q - r * g| ≤ δ * r := by
  obtain ⟨z₀, q₀, hq₀, hs⟩ := hc
  have h1 := ha z₀ q₀ hq₀
  have h2 := abs_le.mp (he z (hb z q hq))
  have h3 := abs_le.mp (he z₀ (hb z₀ q₀ hq₀))
  have hlow : g * r - 3 * (ε * r) ≤ q := by linarith
  have hup := hd z q hq
  have hδr : 0 ≤ δ * r := mul_nonneg hδ.le hr
  have hδh : δ * r * h ≤ δ * r := mul_le_of_le_one_right hδr hh1
  have hδh0 : 0 ≤ δ * r * h := mul_nonneg hδr hh.le
  have hεr : ε * r = δ * r * h / 100 := by rw [hε]; ring
  have hκr : κ * r ≤ δ * r * h / 16 := by
    calc κ * r ≤ δ * h / 16 * r := mul_le_mul_of_nonneg_right hκ hr
      _ = δ * r * h / 16 := by ring
  have hs3 : r * (g + κ + ε) = g * r + κ * r + ε * r := by ring
  have hz0 := mul_nonneg hh.le (abs_nonneg ((z : ℝ) - y))
  refine ⟨le_of_mul_le_mul_left ?_ hh, abs_le.mpr ⟨?_, ?_⟩⟩
  · have : h * (δ * r) = δ * r * h := by ring
    linarith
  · linarith [mul_comm r g]
  · linarith [mul_comm r g]

end TetrominoDeposition.Mix.LocalMotion
