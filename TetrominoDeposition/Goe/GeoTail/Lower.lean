/-
Le Chen. T4 of the short route, fourteenth part: the lower tail of the growth of a rectangle.
Take a stationary parameter z with curve zero and lower the parameter of the bottom edges by
s. The height is then rarely below its mean, and the growth is close to the height, since the
best path rarely leaves the boundary with a large gain, along the bottom or along the left
side. With S = m + n + 2 every loss is at most a constant times S s ^ 2 and every bad event
has probability at most a constant times exp (-S s ^ 3).
-/
module

public import TetrominoDeposition.Goe.GeoTail.OneSide
import Mathlib.Tactic

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Goe.GeoTail

variable {m n : ℕ}

/-! ### The lower tail at one scale -/

/-- **The lower tail at the scale s**, around a parameter z of curve zero. -/
theorem lower_scale {s z S : ℝ} (hS : S = (m + 1) + (n + 1)) (hz : |z| ≤ 1 / 20)
    (cz : curve (m + 1) (n + 1) z = 0) (s0 : 0 < s) (s1 : s ≤ 1 / 1000000) (S1 : 1 ≤ S * s ^ 3)
    (hm : S / 4 ≤ m) (hn : S / 4 ≤ n) :
    (Measure.pi fun _ : Fin (m + 1) × Fin (n + 1) => geo (1 / 2))
        {v | (boxGrow v : ℝ) ≤ slope (m + 1) (n + 1) z - 2000000000 * (S * s ^ 2)} ≤
      9 * ENNReal.ofReal (Real.exp (-(S * s ^ 3))) := by
  set e := ENNReal.ofReal (Real.exp (-(S * s ^ 3))) with he
  have M0 : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
  have N0 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have Sp : 0 < S := by rw [hS]; positivity
  have s2 : s ^ 2 ≤ s := by nlinarith
  have s3 : s ^ 3 ≤ s ^ 2 := by nlinarith [sq_nonneg s]
  have a3 : S * s ^ 3 ≤ S * s ^ 2 := mul_le_mul_of_nonneg_left s3 Sp.le
  have a2 : S * s ^ 2 ≤ S * s := mul_le_mul_of_nonneg_left s2 Sp.le
  have Ss : 1 ≤ S * s := by linarith
  obtain ⟨z1, z2⟩ := abs_le.1 hz
  -- the cutoff
  obtain ⟨K, k1, k2⟩ : ∃ K : ℕ, 100000 * (S * s) ≤ K ∧ (K : ℝ) ≤ 100001 * (S * s) := by
    refine ⟨⌈100000 * (S * s)⌉₊, Nat.le_ceil _, ?_⟩
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ 100000 * (S * s))
    linarith
  have Kle : (K : ℝ) ≤ S / 4 := by
    have := mul_le_mul_of_nonneg_left s1 Sp.le
    linarith
  have Km : K ≤ m := by exact_mod_cast Kle.trans hm
  have Kn : K ≤ n := by exact_mod_cast Kle.trans hn
  -- the walks
  have Ks : (K + 1 : ℝ) * s ^ 2 ≤ 100002 * (S * s ^ 3) := by
    have := mul_le_mul_of_nonneg_right (by linarith : (K + 1 : ℝ) ≤ 100002 * (S * s)) (sq_nonneg s)
    calc (K + 1 : ℝ) * s ^ 2 ≤ 100002 * (S * s) * s ^ 2 := this
      _ = _ := by ring
  have walk : ENNReal.ofReal (Real.exp (200 * (K + 1) * s ^ 2 - s * (100000000 * (S * s ^ 2)))) ≤
      e := by
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have : s * (100000000 * (S * s ^ 2)) = 100000000 * (S * s ^ 3) := by ring
    rw [this]
    linarith
  have room {c a : ℝ} (ac : a ≤ c) (c1 : c ≤ 9 / 10) (gap : c - a ≤ 7 * s) (k : ℕ)
      (hk : k ≤ K) : (k + 1) * mean c - k * mean a + 2 * (100000000 * (S * s ^ 2)) ≤
        1000000000 * (S * s ^ 2) := by
    have g := mean_lip ac c1
    have hk' : (k : ℝ) ≤ 100001 * (S * s) := le_trans (by exact_mod_cast hk) k2
    have p1 : (k : ℝ) * (mean c - mean a) ≤ k * (700 * s) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg k)
    have p2 : (k : ℝ) * (700 * s) ≤ 100001 * (S * s) * (700 * s) :=
      mul_le_mul_of_nonneg_right hk' (by positivity)
    have p3 : 100001 * (S * s) * (700 * s) = 70000700 * (S * s ^ 2) := by ring
    have p4 := mean_le c1
    linarith
  -- the four starts
  have up (y : ℝ) (h1 : z + 4 * s ≤ y) (h2 : y ≤ 1 / 10) :
      2 * (S * s) ≤ curve (m + 1) (n + 1) y := by
    have g := curve_gain M0 N0 (by linarith : -(1 / 10) ≤ z) (by linarith) h2
    have := mul_le_mul_of_nonneg_left (by linarith : 4 * s ≤ y - z) (by positivity : 0 ≤ S / 2)
    rw [cz, ← hS] at g
    linarith
  have down (y : ℝ) (h1 : y ≤ z - 4 * s) (h2 : -(1 / 10) ≤ y) :
      curve (m + 1) (n + 1) y ≤ -(2 * (S * s)) := by
    have g := curve_gain M0 N0 h2 (by linarith : y ≤ z) (by linarith)
    have := mul_le_mul_of_nonneg_left (by linarith : 4 * s ≤ z - y) (by positivity : 0 ≤ S / 2)
    rw [cz, ← hS] at g
    linarith
  have pow : 2 * (S * s ^ 3) ≤ 2 * (S * s) * s ^ 2 := le_of_eq (by ring)
  have near1 : model m n (labelRatio (z + 6 * s)) (keepRatio (z + 6 * s)) (1 / 2) (Bottom m n) ≤
      e := bottom_small s0 (by linarith) (by linarith)
        (fun y hy => up y (by linarith [hy.1]) (by linarith [hy.2])) pow
  have near2 : model m n (labelRatio (z - 6 * s)) (keepRatio (z - 6 * s)) (1 / 2) (Side m n) ≤
      e := side_small s0 (by linarith) (by linarith)
        (fun y hy => down y (by linarith [hy.2]) (by linarith [hy.1])) pow
  have far1 : model (m - K) n (labelRatio (z - s)) (keepRatio (z - s)) (1 / 2)
      (Bottom (m - K) n) ≤ e := by
    refine bottom_small s0 (by linarith) (by linarith) (fun y hy => ?_) pow
    have hy' : |y| ≤ 1 / 10 := abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have c := curve_columns (m := (m : ℝ) + 1) (n := (n : ℝ) + 1) (p := K) (Nat.cast_nonneg K) hy'
    have g := curve_lip M0 N0 hy' (by linarith [hy.2] : y ≤ z) (abs_le.2 ⟨by linarith, by linarith⟩)
    have := mul_le_mul_of_nonneg_left (by linarith [hy.1] : z - y ≤ 3 * s)
      (by positivity : 0 ≤ 10000 * S)
    rw [cz, ← hS] at g
    rw [Nat.cast_sub Km, show (m : ℝ) - K + 1 = m + 1 - K by ring]
    linarith
  have far2 : model m (n - K) (labelRatio z) (keepRatio z) (1 / 2) (Side m (n - K)) ≤ e := by
    refine side_small s0 (by linarith) (by linarith) (fun y hy => ?_) pow
    have hy' : |y| ≤ 1 / 10 := abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have c := curve_rows (m := (m : ℝ) + 1) (n := (n : ℝ) + 1) (p := K) (Nat.cast_nonneg K) hy'
    have g := curve_lip M0 N0 (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith [hy.1] : z ≤ y) hy'
    have := mul_le_mul_of_nonneg_left (by linarith [hy.2] : y - z ≤ 2 * s)
      (by positivity : 0 ≤ 10000 * S)
    rw [cz, ← hS] at g
    rw [Nat.cast_sub Kn, show (n : ℝ) - K + 1 = n + 1 - K by ring]
    linarith
  -- the parameters
  have nz : |z| ≤ 1 / 10 := by linarith
  have nw : |z - s| ≤ 1 / 10 := abs_le.2 ⟨by linarith, by linarith⟩
  have nu : |z + 6 * s| ≤ 1 / 10 := abs_le.2 ⟨by linarith, by linarith⟩
  have nd : |z - 6 * s| ≤ 1 / 10 := abs_le.2 ⟨by linarith, by linarith⟩
  have swap (x : ℝ) : keepRatio x * labelRatio x = 1 / 2 := by rw [mul_comm]; exact ratio_mul x
  set h := slope (m + 1) (n + 1) z - S * s ^ 2 with hh
  set R := 1000000000 * (S * s ^ 2) with hR
  have lost1 : mixedModel m n (z - s) z (Lost m n R h) ≤ 4 * e := by
    have q := label_lip (by linarith : z - s ≤ z + 6 * s) nw
    exact lost_small Km (ratio_mul _) (ratio_mul _) (labelRatio_mem nu).1 (labelRatio_le nu)
      (keepRatio_mem nu) (labelRatio_mem nw).1 (labelRatio_le nw) (keepRatio_mem nw).1
      (keep_lip (by linarith) nz).1 (keepRatio_mem nz).2 s0 (by linarith)
      (room q.1 (labelRatio_le nw) (by linarith [q.2])) near1 far1 walk
  have lost2 : mixedModel m n (z - s) z
      ({y | (grow (cellsOf y) (m + 1) (n + 1) : ℝ) + R ≤ h ∧ h < height y (m + 1) (n + 1)} ∩
        Side m n) ≤ 4 * e := by
    have q := keep_lip (by linarith : z - 6 * s ≤ z) nz
    rw [← flip_lost]
    change model m n _ _ _ _ ≤ _
    rw [← flip_meas (labelRatio_mem nw) (keepRatio_mem nz)]
    refine lost_small Kn (swap (z - 6 * s)) (swap z) (keepRatio_mem nd).1 (keepRatio_le nd)
      (labelRatio_mem nd) (keepRatio_mem nz).1 (keepRatio_le nz) (labelRatio_mem nz).1
      (label_lip (by linarith) nw).1 (labelRatio_mem nw).2 s0 (by linarith)
      (room q.1 (keepRatio_le nz) (by linarith [q.2])) ?_ ?_ walk
    · rw [flip_meas (labelRatio_mem nd) (keepRatio_mem nd), flip_bottom]; exact near2
    · rw [flip_meas (labelRatio_mem nz) (keepRatio_mem nz), flip_bottom]; exact far2
  have low : mixedModel m n (z - s) z {y | (height y (m + 1) (n + 1) : ℝ) ≤ h} ≤ e := by
    refine (height_low (A := S * s ^ 2) (by linarith) nw nz fun y hy =>
      slope_ge M0 N0 (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩) nz cz).trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (le_of_eq (by ring))))
  rw [← cells_law (m := m) (n := n) (labelRatio_mem nw).1.le (labelRatio_mem nw).2
    (keepRatio_mem nz).1.le (keepRatio_mem nz).2 (by norm_num) (by norm_num),
    Measure.map_apply (measurable_of_countable _) (to_countable _).measurableSet]
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans ((add_le_add low
    ((measure_union_le _ _).trans (add_le_add lost1 lost2))).trans_eq (by ring)))
  intro y hy
  have hy' : (grow (cellsOf y) (m + 1) (n + 1) : ℝ) ≤
      slope (m + 1) (n + 1) z - 2000000000 * (S * s ^ 2) := hy
  rcases le_or_gt (height y (m + 1) (n + 1) : ℝ) h with c | c
  · exact Or.inl c
  have g : (grow (cellsOf y) (m + 1) (n + 1) : ℝ) + R ≤ h := by rw [hR, hh]; linarith
  rcases le_total (height (noBot y) (m + 1) (n + 1)) (height (noLeft y) (m + 1) (n + 1)) with f | f
  · exact Or.inr (Or.inl ⟨⟨g, c⟩, f⟩)
  · exact Or.inr (Or.inr ⟨⟨g, c⟩, f⟩)

end TetrominoDeposition.Goe.GeoTail
