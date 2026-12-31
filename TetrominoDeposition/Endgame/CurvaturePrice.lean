/-
Le Chen. Pay for clipping a chosen input and for its shortfall. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.CurvatureRampValue
public import TetrominoDeposition.Gaussian.WalkBounds

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame.Curvature

open Graphical Cell

/-- The direction input bounds the expectation of this quantity
separately at each sign, for the same pair of clocks and auxiliary
coordinate. In this proof B denotes the physical height scale. -/
def price (c B m : ℝ) (i q : ℤ) :=
  Real.exp (c * (|(i:ℝ)| / B^2 + max 0 (m - q) / B))

lemma price_cost {c B m : ℝ} (i q : ℤ) (hc : 0 < c) (hb : 0 < B) :
    m - q ≤ B/c * price c B m i q ∧
    (c * |(i:ℝ)| / B^2)^2 ≤ 4 * price c B m i q := by
  let x := c * (|(i:ℝ)| / B^2 + max 0 (m - q) / B)
  have hp : c * |(i:ℝ)| / B^2 ≤ x := by
    unfold x
    rw [mul_add, ← mul_div_assoc]
    exact le_add_of_nonneg_right (by positivity)
  constructor
  · have he : c * max 0 (m - q) / B ≤ Real.exp x := by
      have ht := Real.add_one_le_exp x
      unfold x at *
      rw [mul_div_assoc]
      linarith only [ht, show 0 ≤ c * (|(i:ℝ)| / B^2) by positivity]
    apply (le_max_right 0 (m - q)).trans
    change _ ≤ B/c * Real.exp x
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    rw [div_le_iff₀ hb] at he
    linarith only [he]
  · have he : c * |(i:ℝ)| / B^2 ≤ 2 * Real.exp (x/2) := by
      linarith only [hp, Real.add_one_le_exp (x/2)]
    apply (pow_le_pow_left₀ (by positivity) he 2).trans_eq
    rw [mul_pow, sq (Real.exp _), ← Real.exp_add, add_halves]
    norm_num [price, x]

lemma price_ramp {H c B : ℝ} {r : ℕ} (i q : ℤ) (m : ℝ)
    (hc : 0 < c) (hb : 0 < B) (hH : 0 < H)
    (hr : 4*H/c^2 * B^2 ≤ (r:ℝ)) :
    H/B * |(i:ℝ) - overlap (-r) r i| + (m - q) ≤
      ((1+1/c)*B) * price c B m i q := by
  have hr' : 0 < (r:ℝ) := lt_of_lt_of_le (by positivity) hr
  obtain ⟨hq,hi⟩ := price_cost (m := m) i q hc hb
  have ha := (mul_le_mul_of_nonneg_left hr
    (abs_nonneg ((i:ℝ) - overlap (-r) r i))).trans (clamp_error hr' i)
  rw [div_mul_eq_mul_div, ← mul_div_assoc, div_le_iff₀ (by positivity)] at ha
  rw [div_pow, mul_pow, sq_abs, div_le_iff₀ (by positivity)] at hi
  have hj : H/B * |(i:ℝ) - overlap (-r) r i| ≤ B * price c B m i q := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hb]
    apply le_of_mul_le_mul_left _ (show 0 < 4*B^2 by positivity)
    linarith only [ha,hi]
  exact (add_le_add hj hq).trans_eq (by ring)

lemma ramp_offer {Ω : Type*} {D : LocalData Ω} {ω : Ω} {i q : ℤ} {t r : ℕ}
    {c H p : ℝ} (hn : good (D.N ω))
    (hq : q ∈ weightsAt (D.N ω) (marks (D.A ω)) 0 t i 0)
    (hc : 0 < c) (hb : 0 < D.B t) (hH : 0 < H)
    (hr : 4*H/c^2 * D.width t ≤ (r:ℝ)) (hp : |p| = H / D.B t) (X : Profile ℝ) :
    X i + (p*i - ((1+1/c)*D.B t)*price c (D.B t) (t*D.v) i q) ≤
      rampValue D t r (ω,X) p := by
  obtain ⟨l,hl⟩ := hq
  have hm := (full_max hn (D.A ω) t 0 (shifted r p X)).2 (mem_image_of_mem _
    (show (l,i,q) ∈ routes (D.N ω) (marks (D.A ω)) 0 t 0 from hl))
  have h := price_ramp i q (t*D.v) hc hb hH hr
  have h₁ := le_abs_self (p * ((i:ℝ) - overlap (-r) r i))
  rw [abs_mul,hp] at h₁
  simp only [Endgame.offer, shifted] at hm
  unfold rampValue
  dsimp only
  linarith only [h₁,h,hm]

end TetrominoDeposition.Endgame.Curvature
