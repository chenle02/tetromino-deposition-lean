/-
Le Chen. Control the discarded part using one higher moment. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.DoubleMomentsComparison

@[expose] public section
noncomputable section

open MeasureTheory Filter Finset

namespace TetrominoDeposition.Endgame.Three

def majorant (L : ℝ) (m : ℕ) (x : Point) : ℝ :=
  (∑ i, |x i| ^ (m+3)) / L ^ m

variable {L : ℝ} {P : Measure Point} [IsProbabilityMeasure P] {m : ℕ}

lemma majorant_nonneg (hL : 0 < L) (m : ℕ) (x : Point) : 0 ≤ majorant L m x :=
  div_nonneg (sum_nonneg fun i _ => pow_nonneg (abs_nonneg (x i)) _) (by positivity)

lemma majorant_bound (hL : 1 ≤ L) (s : List (Fin 3)) (hs : s.length ≤ 3) :
    (5*L)^s.length ≤ 125 * L^3 := by
  have h := pow_le_pow_right₀ (show 1 ≤ 5*L by linarith) hs
  exact h.trans_eq (by ring)

lemma outside (hL : 1 ≤ L) (s : List (Fin 3)) (hs : s.length ≤ 3)
    (m : ℕ) (x : Point) (hx : ¬∀ i, |x i| ≤ L) :
    (5*L)^s.length + |poly s x| ≤ 126 * majorant L m x := by
  obtain ⟨j, _, hj⟩ := univ.exists_max_image (fun i => |x i|) univ_nonempty
  have hmax (i) := hj i (mem_univ i)
  have hl : L ≤ |x j| := le_of_not_ge fun h => hx fun i => (hmax i).trans h
  have hp : 0 < L := by linarith
  have hd : |x j|^3 ≤ majorant L m x := by
    rw [majorant, le_div_iff₀ (by positivity : 0 < L^m)]
    calc
      _ ≤ |x j|^3 * |x j|^m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hl _) (by positivity)
      _ = |x j|^(m+3) := by rw [pow_add, mul_comm]
      _ ≤ _ := single_le_sum (f := fun i => |x i| ^ (m+3))
        (fun _ _ => by positivity) (mem_univ j)
  have ha := (poly_bound s hmax).trans (pow_le_pow_right₀ (hL.trans hl) hs)
  have hb := pow_le_pow_left₀ hp.le hl 3
  linarith [majorant_bound hL s hs]

lemma poly_int (hL : 1 ≤ L) (hi : Integrable (majorant L m) P)
    (s : List (Fin 3)) (hs : s.length ≤ 3) : Integrable (poly s) P := by
  have hc : Continuous (poly s) := continuous_list_prod (f := fun i (x : Point) => x i)
    s fun i _ => continuous_apply i
  refine ((integrable_const (L^s.length)).add
    (hi.const_mul 126)).mono' hc.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  change ‖poly s x‖ ≤ L^s.length + 126 * majorant L m x
  rw [Real.norm_eq_abs]
  have hp : 0 < L := by linarith
  by_cases hx : ∀ i, |x i| ≤ L
  · exact (poly_bound s hx).trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) (majorant_nonneg hp m x)))
  · linarith [outside hL s hs m x hx, show 0 ≤ (5*L)^s.length by positivity,
      show 0 ≤ L^s.length by positivity]

namespace Mesh

variable (g : Mesh)

lemma point_error (m : ℕ) (s : List (Fin 3)) (hs : s.length ≤ 3)
    {z : Point} (hz : ∀ i, g.L ≤ z i) (x : Point) :
    |g.L * (g.approxProduct s z x - g.h * poly s x)| ≤
      g.h * (g.h * (5*g.L)^s.length + g.L * 126 * majorant g.L m x) := by
  have hl := g.positive
  have hh := g.pos
  by_cases hx : ∀ i, |x i| ≤ g.L
  · refine (g.high_error s hx hz).trans ?_
    rw [mul_add, sq, mul_assoc]
    exact le_add_of_nonneg_right (mul_nonneg hh.le
      (mul_nonneg (by positivity) (majorant_nonneg hl m x)))
  rw [abs_mul, abs_of_pos hl]
  have ha := abs_sub (g.approxProduct s z x) (g.h * poly s x)
  rw [abs_mul, abs_of_pos hh] at ha
  calc
    _ ≤ g.L * (g.h * (5*g.L)^s.length + g.h * |poly s x|) :=
      mul_le_mul_of_nonneg_left (ha.trans (add_le_add_left (g.approx_bound s x z) _)) hl.le
    _ = g.h * (g.L * ((5*g.L)^s.length + |poly s x|)) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hh.le
      rw [mul_assoc g.L 126]
      exact (mul_le_mul_of_nonneg_left (outside g.large s hs m x hx) hl.le).trans
        (le_add_of_nonneg_left (by positivity))

lemma mean_error (hp : ∀ i, Integrable (fun x : Point => x i) P)
    (hi : Integrable (majorant g.L m) P) (s : List (Fin 3)) (hs : s.length ≤ 3)
    (z : Point) (hz : ∀ i, g.L ≤ z i) :
    |g.L * ((∫ x, g.approxProduct s z x ∂P) - g.h * ∫ x, poly s x ∂P)| ≤
      g.h * (g.h * (5*g.L)^s.length + g.L * 126 * ∫ x, majorant g.L m x ∂P) := by
  have ha := g.approx_int hp s z
  have hb := (poly_int g.large hi s hs).const_mul g.h
  have hc := hi.const_mul (g.L * 126)
  have hd := integrable_const (μ := P) (g.h * (5*g.L)^s.length)
  rw [← integral_const_mul, ← integral_sub ha hb, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans ?_
  refine (integral_mono ((ha.sub hb).const_mul g.L).abs
    ((hd.add hc).const_mul g.h) (g.point_error m s hs hz)).trans_eq ?_
  simp only [Pi.add_apply, integral_const_mul, integral_add hd hc, integral_const,
    probReal_univ, one_smul]

lemma moment_gap {Q : Measure Point} [IsProbabilityMeasure Q]
    (hp : ∀ i, Integrable (fun x : Point => x i) P)
    (hq : ∀ i, Integrable (fun x : Point => x i) Q)
    (hi : Integrable (majorant g.L m) P) (hj : Integrable (majorant g.L m) Q)
    {D : ℝ} (hd : g.h ≤ D) (ho : ∀ z, |(∫ x, offer z x ∂P) - (∫ x, offer z x ∂Q)| ≤ D)
    (s : List (Fin 3)) (hs : s.length ≤ 3) :
    |(∫ x, poly s x ∂P) - (∫ x, poly s x ∂Q)| ≤
      500 * g.L^2 * D + 126 * ((∫ x, majorant g.L m x ∂P) + ∫ x, majorant g.L m x ∂Q) := by
  have hD := g.pos.trans_le hd
  have hl := g.positive
  have ha := g.compare hp hq hD.le ho s (g.mean_error hp hi s hs) (g.mean_error hq hj s hs)
  rw [abs_mul, abs_of_pos hl] at ha
  apply le_of_mul_le_mul_left _ hl
  have hb := mul_le_mul_of_nonneg_left (majorant_bound g.large s hs) hD.le
  have hc := mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ (5*g.L)^s.length)
  linarith

end Mesh

end TetrominoDeposition.Endgame.Three
