/- Le Chen. The cost of tilting the current on the characteristic. -/
module

public import TetrominoDeposition.Goe.GeoBrownian.Profile
public import TetrominoDeposition.Goe.GeoLimitTarget

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
open TetrominoDeposition.Goe.ExpLayer

namespace TetrominoDeposition.Goe.Geo.Tilt

variable {T : Type} [MeasurableSpace T] {μ : Measure T} [IsProbabilityMeasure μ]
  {w : T → Weights} {n L : ℕ} {h : ℝ}

def ray (L : ℕ) : ℤ := ↑(L / 3)

lemma levels_exact (hd : IsDyadic h) : ∀ᶠ m in atTop,
    (levels h m : ℝ) = h * scale m ∧ (3:ℝ) * ray (levels h m) = levels h m := by
  obtain ⟨r,j,rfl⟩ := hd
  filter_upwards [eventually_ge_atTop j] with m hm
  have e : (r:ℝ) / 2^j * scale m = ((r * 2^(m-j) * 3 : ℕ) : ℝ) := by
    unfold scale
    rw [← Nat.add_sub_of_le hm, pow_add, Nat.add_sub_cancel_left]
    push_cast
    field_simp
  unfold levels
  rw [e,Nat.floor_natCast]
  simp [ray,mul_comm]

lemma height_cube (n : ℕ) : height n ^ 3 = 24 * n := by
  unfold height
  rw [mul_pow, sigma_cube, ← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
  norm_num

lemma current_mean (hw : FairWeights μ w) (p : ℝ) (n L : ℕ) (j : ℤ) :
    Integrable (fun q : T × Sample => output n L (w q.1) q.2 j) (μ.prod (law p)) ∧
    ∫ q : T × Sample, output n L (w q.1) q.2 j ∂μ.prod (law p) =
      (L * m (-drift p n) + (-j:ℤ) * (m (-drift p n) - m (drift p n)) - 2*L - j) / height n := by
  obtain ⟨i,e⟩ := geoRowMean _ _ (flipped p n) _ _ _ _ (start hw p n) L (-j)
  simp only [a,b,mean] at e
  unfold output Reverse.height
  refine ⟨((i.sub (integrable_const _)).sub (integrable_const _)).div_const _, ?_⟩
  have ir : Integrable (fun q : T × Sample => rows (profile n q.2) (layersOf (w q.1)) L (-j) - 2*L) (μ.prod (law p)) := i.sub (integrable_const (2*(L:ℝ)))
  rw [integral_div, integral_sub ir (integrable_const (j:ℝ)),
    integral_sub i (integrable_const _), e]
  simp

lemma mean_ray (hw : FairWeights μ w) (p : ℝ) (hn : 0 < n)
    (hl : (L:ℝ) = h * n) (hr : (3:ℝ) * ray L = L) :
    ∫ q : T × Sample, output n L (w q.1) q.2 (ray L) ∂μ.prod (law p) =
      9 * h * p^2 / (2 * (3 * root (drift p n) + drift p n + 8)) := by
  rw [(current_mean hw p n L _).2, Int.cast_neg]
  have e : (ray L : ℝ) = L / 3 := by linarith
  rw [e]
  let d := drift p n
  have den : 0 < 3 * root d + d + 8 := by
    linarith [(abs_lt.mp (root_gt d)).1, abs_nonneg d, root_gt d]
  have hu := height_pos hn
  have et : d - 1 = 9 * p / height n := (eq_div_iff hu.ne').mpr (by
    rw [mul_comm]; exact tilt_units p hn)
  calc
    _ = (L:ℝ) * ((m d + 2*m (-d) - 7)/3) / height n := by unfold d; ring
    _ = _ := by
      rw [cost, et, hl]
      change _ = 9 * h * p^2 / (2 * (3 * root d + d + 8))
      field_simp
      ring_nf
      rw [height_cube]
      ring

lemma limit_mean (hw : FairWeights μ w) (p : ℝ) (hd : IsDyadic h)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Tendsto (fun m => ∫ q : T × Sample, output (scale (φ m)) (levels h (φ m)) (w q.1) q.2
      (ray (levels h (φ m))) ∂μ.prod (law p)) atTop (𝓝 (h*p^2/4)) := by
  have ht : Tendsto scale atTop atTop := by
    refine tendsto_atTop_mono (f := fun m : ℕ => 2^m) ?_ (tendsto_pow_atTop_atTop_of_one_lt (by decide))
    intro m; unfold scale; omega
  have d := (drift_limit p).comp (ht.comp hφ.tendsto_atTop)
  have r := (show Continuous root by unfold root; fun_prop).continuousAt.tendsto.comp d
  have den := (((r.const_mul 3).add d).add_const 8).const_mul 2
  have l := (tendsto_const_nhds (x := 9*h*p^2)).div den (by rw [root_one]; norm_num)
  rw [root_one, show 9*h*p^2/(2*(3*(3:ℝ)+1+8)) = h*p^2/4 by ring] at l
  refine l.congr' ?_
  filter_upwards [hφ.tendsto_atTop.eventually (levels_exact hd)] with m hm
  exact (mean_ray hw p (show 0 < scale (φ m) by unfold scale; positivity) hm.1 hm.2).symm

end TetrominoDeposition.Goe.Geo.Tilt
