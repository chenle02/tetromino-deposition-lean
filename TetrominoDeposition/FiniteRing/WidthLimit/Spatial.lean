/- Le Chen. T:width-limit. Control of the spatial power averages at a moving time. Book, Chapter
6. -/
module

public import TetrominoDeposition.FiniteRing.WidthLimit.Sparse
public import TetrominoDeposition.FiniteRing.WidthLimit.Rotation

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter MeasureTheory ProbabilityTheory Function Set
open scoped Topology

namespace TetrominoDeposition.FiniteRing.Limit

open Graphical LineVariance TetrominoDeposition.Ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure Mark} [IsProbabilityMeasure μ] {N : Ω → Counts} {B : Ω → Marks}

lemma spatial (h : Inputs μ P N B) {L : ℕ → ℕ} [∀ i, NeZero (L i)]
    (hL : Tendsto L atTop atTop) (ha : ∀ i, Admissible (L i) μ)
    {s : ℕ → Time} {t : Time} (hs : Tendsto s atTop (𝓝 t)) (q : ℕ) :
    Tendsto (fun i => mse P (fun ω => avg q (board (L i) (N ω) (B ω) (s i)))
      (moment P N B t q)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hδ : 0 < ε / 4 := by positivity
  obtain ⟨n,z,hz⟩ := sparse h t q hδ
  let X (i : ℕ) (j : Fin (n+1)) (ω : Ω) := board (L i) (N ω) (B ω) (s i) (z j) ^ q
  let Y (j : Fin (n+1)) (ω : Ω) := site q t (z j) (N ω) (B ω)
  have bound : ∀ᶠ i in atTop, ∀ j, mse P (fun ω => X i j ω - Y j ω) 0 ≤ ε / 4 := by
    rw [eventually_all]
    exact fun j => (observe h hL ha hs q (z j)).eventually (ge_mem_nhds hδ)
  filter_upwards [bound] with i hi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (mse_nonneg _ _ _)]
  have rot := rotate_sample (board_stats h (ha i) (s i)) q (column_mem h (ha i) (s i) q)
    (fun j => (z j : ZMod (L i))) (moment P N B t q)
  have rep := replace_sample (X := X i) (Y := Y)
    (fun j => column_mem h (ha i) (s i) q (z j)) (fun j => site_mem h t (z j) q) hi
    (moment P N B t q)
  refine (rot.trans rep).trans_lt ?_
  exact (mul_lt_mul_of_pos_left (add_lt_add_right hz _) (by norm_num : (0:ℝ)<2)).trans_eq
    (by ring)

/-- In particular the means converge, including at the left endpoint of time. -/
lemma spatial_mean (h : Inputs μ P N B) {L : ℕ → ℕ} [∀ i, NeZero (L i)]
    (hL : Tendsto L atTop atTop) (ha : ∀ i, Admissible (L i) μ)
    {s : ℕ → Time} {t : Time} (hs : Tendsto s atTop (𝓝 t)) (q : ℕ) :
    Tendsto (fun i => ∫ ω, avg q (board (L i) (N ω) (B ω) (s i)) ∂P)
      atTop (𝓝 (moment P N B t q)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(spatial h hL ha hs q).eventually (gt_mem_nhds (pow_pos hε 2))] with i hi
  rw [Real.dist_eq]
  apply lt_of_pow_lt_pow_left₀ 2 hε.le
  rw [sq_abs]
  unfold mse at hi
  rw [square_center (avg_mem h (ha i) (s i) q)] at hi
  exact (le_add_of_nonneg_left (variance_nonneg _ _)).trans_lt hi

end TetrominoDeposition.FiniteRing.Limit
