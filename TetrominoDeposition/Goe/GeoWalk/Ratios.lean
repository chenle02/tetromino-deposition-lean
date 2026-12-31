/- Le Chen. Tilted geometric walks for T:goe-flat. Ratios are ordered by labels.
The mean difference is d. Writing the two means as 1+u, 1+v gives u v = 2. -/
module

public import TetrominoDeposition.Goe.GeoLayer.Closure

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace TetrominoDeposition.Goe.Geo.Tilt

def root (d : ℝ) := Real.sqrt (d ^ 2 + 8)
def m (d : ℝ) := 1 + (root d + d) / 2
def ratio (d : ℝ) := m d / (1 + m d)
def drift (p : ℝ) (n : ℕ) := 1 + p * sigma / (ell * (n : ℝ) ^ (1/3 : ℝ))
def a (p : ℝ) (n : ℕ) := ratio (drift p n)
def b (p : ℝ) (n : ℕ) := ratio (-drift p n)

lemma sigma_pos : 0 < sigma := by unfold sigma; positivity
lemma ell_pos : 0 < ell := by unfold ell; have := sigma_pos; positivity

lemma sigma_cube : sigma ^ 3 = 24 := by
  unfold sigma
  rw [← Real.rpow_mul_natCast (by norm_num)]
  norm_num

lemma root_neg (d : ℝ) : root (-d) = root d := by simp [root]

lemma root_sq (d : ℝ) : root d ^ 2 = d ^ 2 + 8 :=
  Real.sq_sqrt (by positivity)

lemma root_gt (d : ℝ) : |d| < root d := by
  exact (Real.lt_sqrt (abs_nonneg d)).mpr (by rw [sq_abs]; linarith)

lemma m_pos (d : ℝ) : 0 < m d := by
  unfold m
  linarith [(abs_lt.mp (root_gt d)).1]

lemma bounds (d : ℝ) : 0 < ratio d ∧ ratio d < 1 := by
  have := m_pos d
  exact ⟨div_pos this (by positivity), (div_lt_one (by positivity)).mpr (by linarith)⟩

lemma mean (d : ℝ) : ratio d / (1 - ratio d) = m d := by
  have hm := m_pos d
  rw [div_eq_iff (sub_pos.mpr (bounds d).2).ne']
  unfold ratio
  field_simp
  ring

lemma ratios (d : ℝ) : EdgeRatios (ratio d) (ratio (-d)) := by
  refine ⟨(bounds d).1, (bounds d).2, (bounds (-d)).1, (bounds (-d)).2, ?_⟩
  have h := m_pos d
  have h' := m_pos (-d)
  unfold ratio
  field_simp
  unfold m
  rw [root_neg]
  nlinarith [root_sq d]

lemma edges (p : ℝ) (n : ℕ) : EdgeRatios (a p n) (b p n) := ratios _

lemma tilt (p : ℝ) (n : ℕ) :
    a p n / (1 - a p n) - b p n / (1 - b p n) =
      1 + p * sigma / (ell * (n : ℝ) ^ (1 / 3 : ℝ)) := by
  unfold a b
  rw [mean, mean]
  unfold m
  rw [root_neg]
  change _ = drift p n
  ring

lemma drift_limit (p : ℝ) : Tendsto (drift p) atTop (𝓝 1) := by
  unfold drift
  have hh : Tendsto (fun n : ℕ => ell * (n : ℝ) ^ (1/3 : ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop ell_pos
  simpa only [add_zero] using
    (tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := p * sigma)).div_atTop hh)

lemma ratio_cont : Continuous ratio := by
  apply Continuous.div
  · unfold m root; fun_prop
  · unfold m root; fun_prop
  · intro d
    exact ne_of_gt (add_pos one_pos (m_pos d))

lemma root_one : root 1 = 3 := by
  apply (sq_eq_sq₀ (show 0 ≤ root 1 from Real.sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ 3)).mp
  rw [root_sq]
  norm_num

lemma a_limit (p : ℝ) : Tendsto (a p) atTop (𝓝 (3/4)) := by
  have h : ratio 1 = 3/4 := by norm_num [ratio, m, root_one]
  rw [← h]
  exact (ratio_cont.tendsto _).comp (drift_limit p)

lemma b_limit (p : ℝ) : Tendsto (b p) atTop (𝓝 (2/3)) := by
  have h : ratio (-1) = 2/3 := by norm_num [ratio, m, root_neg, root_one]
  rw [← h]
  exact (ratio_cont.tendsto _).comp (drift_limit p).neg

/-- Exact defect for a duration of one level on the characteristic ray. -/
lemma cost (d : ℝ) :
    (m d + 2 * m (-d) - 7) / 3 =
      4 * (d-1)^2 / (3 * (3 * root d + d + 8)) := by
  have h : 0 < 3 * root d + d + 8 := by
    linarith [(abs_lt.mp (root_gt d)).1, abs_nonneg d, root_gt d]
  rw [eq_div_iff (by positivity)]
  unfold m
  rw [root_neg]
  nlinarith [root_sq d]

end TetrominoDeposition.Goe.Geo.Tilt
