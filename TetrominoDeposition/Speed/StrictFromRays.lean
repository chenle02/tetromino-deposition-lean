/-
Le Chen. Real analysis for the strict clauses of P:power-strict: a convex even function above
|x| whose affine pieces extend to rays, with a chord from 0 of slope below one, is strictly
convex near zero; a continuous strictly convex function has a positive curvature margin at
fixed step. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Speed.StrictNearZeroTarget
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Topology.Order.Compact

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Speed

variable {g : ℝ → ℝ}

/-- If the two adjacent slopes at x < y < z agree, g is affine on [x, y]. -/
lemma affine_of_slopes (hc : ConvexOn ℝ univ g) {x y z : ℝ} (hxy : x < y) (hyz : y < z)
    (he : (g y - g x) / (y - x) = (g z - g y) / (z - y)) :
    ∀ w ∈ Icc x y, g w = (g y - g x) / (y - x) * w + (g x - (g y - g x) / (y - x) * x) := by
  set m := (g y - g x) / (y - x) with hm
  have hp : 0 < y - x := sub_pos.2 hxy
  intro w ⟨hw1, hw2⟩
  rcases eq_or_lt_of_le hw1 with rfl | hw1
  · ring
  rcases eq_or_lt_of_le hw2 with rfl | hw2
  · rw [hm]; field_simp; ring
  have h1 := hc.slope_mono_adjacent (mem_univ x) (mem_univ y) hw1 hw2
  have h2 := hc.slope_mono_adjacent (mem_univ w) (mem_univ z) hw2 hyz
  rw [← he] at h2
  have hq : 0 < y - w := sub_pos.2 hw2
  have hr : 0 < w - x := sub_pos.2 hw1
  rw [div_le_div_iff₀ hr hq] at h1
  rw [hm, div_le_div_iff₀ hq hp] at h2
  have hmx : m * (y - x) = g y - g x := by rw [hm]; field_simp
  nlinarith [hmx]

/-- Strict convexity on [−a, a] from affine rays. -/
lemma strict_of_rays (hc : ConvexOn ℝ univ g) (heven : ∀ x, g (-x) = g x)
    (hlow : ∀ x, |x| ≤ g x) (hr : AffineRays g) {a u₁ : ℝ} (ha : 0 ≤ a) (hau : a < u₁)
    (hk : g u₁ - g 0 < u₁ - a) : StrictConvexOn ℝ (Icc (-a) a) g := by
  have hmin : ∀ x, g 0 ≤ g x := fun x => by
    have := hc.2 (mem_univ x) (mem_univ (-x)) (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    simp only [smul_eq_mul, heven] at this
    have e : (1/2 : ℝ) * x + 1/2 * -x = 0 := by ring
    rw [e] at this; linarith
  refine strictConvexOn_of_slope_strict_mono_adjacent (convex_Icc _ _) ?_
  intro x y z hx hz hxy hyz
  refine lt_of_le_of_ne (hc.slope_mono_adjacent (mem_univ x) (mem_univ z) hxy hyz) fun he => ?_
  set m := (g y - g x) / (y - x) with hm
  have hp : 0 < y - x := sub_pos.2 hxy
  have hmx : m * (y - x) = g y - g x := by rw [hm]; field_simp
  have hy : y ≤ a := (hyz.trans_le hz.2).le
  rcases hr x y m (g x - m * x) hxy (affine_of_slopes hc hxy hyz he) with hR | hL
  · -- right ray: slope at least one, but the chord to u₁ has slope below one
    have hm1 : 1 ≤ m := by
      by_contra hlt
      push Not at hlt
      set w := max x ((g x - m * x + 1) / (1 - m)) with hw
      have h1 : 0 < 1 - m := sub_pos.2 hlt
      have hwx : x ≤ w := le_max_left _ _
      have hw2 : (g x - m * x + 1) / (1 - m) ≤ w := le_max_right _ _
      rw [div_le_iff₀ h1] at hw2
      have := (le_abs_self w).trans (hlow w)
      rw [hR w hwx] at this
      nlinarith
    have hs := hc.slope_mono_adjacent (mem_univ x) (mem_univ u₁) hxy (hy.trans_lt hau)
    rw [← hm, le_div_iff₀ (sub_pos.2 (hy.trans_lt hau))] at hs
    nlinarith [hmin y]
  · -- left ray: slope at most minus one, but the chord from −u₁ has slope above minus one
    have hm1 : m ≤ -1 := by
      by_contra hlt
      push Not at hlt
      set w := min y (-(g x - m * x + 1) / (1 + m)) with hw
      have h1 : 0 < 1 + m := by linarith
      have hwy : w ≤ y := min_le_left _ _
      have hw2 : w ≤ -(g x - m * x + 1) / (1 + m) := min_le_right _ _
      rw [le_div_iff₀ h1] at hw2
      have := (neg_le_abs w).trans (hlow w)
      rw [hL w hwy] at this
      nlinarith
    have hxa : -a ≤ x := hx.1
    have hs := hc.slope_mono_adjacent (mem_univ (-u₁)) (mem_univ y) (by linarith) hxy
    rw [← hm, div_le_iff₀ (by linarith), heven] at hs
    nlinarith [hmin x]

/-- A positive curvature margin at a fixed step, from continuity on a compact set. -/
lemma curvature_margin (hg : Continuous g) {a h : ℝ} (hs : StrictConvexOn ℝ (Icc (-a) a) g)
    (hh : 0 < h) (hha : h ≤ a) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : ℝ, |u| ≤ a - h → c ≤ (g (u+h) + g (u-h))/2 - g u := by
  set f := fun u => (g (u+h) + g (u-h))/2 - g u with hf
  have hfc : Continuous f := by fun_prop
  obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_Icc (a := -(a-h)) (b := a-h)).exists_isMinOn
    ⟨0, by constructor <;> linarith⟩ hfc.continuousOn
  have hpos : 0 < f u₀ := by
    have h1 : u₀ - h ∈ Icc (-a) a := ⟨by linarith [hu₀.1], by linarith [hu₀.2]⟩
    have h2 : u₀ + h ∈ Icc (-a) a := ⟨by linarith [hu₀.1], by linarith [hu₀.2]⟩
    have := hs.2 h1 h2 (by linarith) (show (0:ℝ) < 1/2 by norm_num)
      (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at this
    have e : (1/2 : ℝ) * (u₀ - h) + 1/2 * (u₀ + h) = u₀ := by ring
    rw [e] at this
    simp only [hf]; linarith
  refine ⟨f u₀, hpos, fun u hu => hmin ⟨?_, ?_⟩⟩ <;> [linarith [neg_abs_le u]; linarith [le_abs_self u]]

end TetrominoDeposition.Speed
