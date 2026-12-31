/-
Le Chen. The edge, module 12: the separated covariance of two
flat scores, at distances of order α r.
-/
module

public import TetrominoDeposition.Mix.Edge.Reach
public import TetrominoDeposition.Cell.Edge.Separated

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace TetrominoDeposition.Mix.Edge

open Graphical Cell Chord Cell.Edge

variable {α : unitInterval} {P : Measure Film} [IsProbabilityMeasure P]

/-- The 80th moment of the centred profile at any site, for 1 ≤ r ≤ T (E:power-edge-size, by
translation from the site 0, where the deviation is at most X_r or Y_r). -/
lemma cprof_moment {ε K T : ℝ} (E : Triple α P ε K T) {r : Time}
    (h1 : 1 ≤ (α:ℝ) * r) (hT : (α:ℝ) * r ≤ T) (a : ℤ) :
    ∫ f, |prof r a f - r * v0 P| ^ pe ∂P ≤
      2 * Mu α K r ^ pe := by
  have hcP := E.clocks
  have hα := E.pos
  set v := v0 P
  have hΦ : Measurable fun g : ℤ → ℝ => |g 0 - r * v| ^ pe := by fun_prop
  have hs := prof_shift hcP r a hΦ
  simp only [zero_add] at hs
  rw [hs]
  obtain ⟨mX, mY⟩ := E.sizes r h1 hT
  have iX := E.Xs_pow r
  have iY := E.Ys_pow r
  calc ∫ f, |prof r 0 f - r * v| ^ pe ∂P ≤
        ∫ f, (|Xs P α r f| ^ pe + |Ys P r f| ^ pe) ∂P := by
        refine integral_mono_ae (cprof_pow_int hcP hα r 0) (iX.add iY) ?_
        filter_upwards [film_ready hcP] with f hf
        rw [prof_flat hf]
        refine cen_le_XY ?_ ?_
        · exact le_Xs (zero_mem_sites _) f
        · have e : Ys P r f = max (r * v - flat frames flags r 0 f) 0 := rfl
          rw [e]
          exact le_max_of_le_left (by linarith)
    _ = (∫ f, |Xs P α r f| ^ pe ∂P) + ∫ f, |Ys P r f| ^ pe ∂P :=
        integral_add iX iY
    _ ≤ _ := by linarith

lemma dev_bound (hcP : MarkedClocks α P frames flags) {r : Time} {k : ℕ} {L c : ℝ}
    (hL : 0 < L) (x : ℤ) :
    ∀ᵐ f ∂P, |(prof r x f - c) - clipB L (tprof r x k f - c)| ≤ |prof r x f - c| ^ 4 / L ^ 3 +
      2 * L * (toMeasurable P (farSet r x k)).indicator (fun _ => 1) f := by
  filter_upwards [film_ready hcP] with f hf
  by_cases hc : f ∈ farSet r x k
  · have hm : f ∈ toMeasurable P (farSet r x k) := subset_toMeasurable _ _ hc
    rw [Set.indicator_of_mem hm, mul_one]
    have h1 := abs_sub (prof r x f - c) (clipB L (tprof r x k f - c))
    have h2 := abs_clipB hL.le (tprof r x k f - c)
    have h3 := abs_le_trunc (x := prof r x f - c) hL
    linarith
  · have he : prof r x f = tprof r x k f := prof_near hf hc
    rw [← he]
    have h1 := clip_err (x := prof r x f - c) hL
    have h2 : 0 ≤ 2 * L * (toMeasurable P (farSet r x k)).indicator (fun _ => (1:ℝ)) f :=
      mul_nonneg (by linarith) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    linarith

/-- **Separated covariance, uniformly.** For every κ > 0 a first age r₀, before the fraction,
such that for sites at distance at least A α r, A ≥ 2000, the covariance of the flat scores is
at most κ M_r². -/
theorem sep_cov {κ : ℝ} (hκ : 0 < κ) : ∃ r₀ : ℝ, 1 ≤ r₀ ∧
    ∀ (α : unitInterval) (P : Measure Film) [IsProbabilityMeasure P] (ε K T : ℝ),
      Triple α P ε K T → ∀ r : Time, r₀ ≤ (α:ℝ) * r → (α:ℝ) * r ≤ T →
      ∀ A : ℝ, 2000 ≤ A → ∀ a b : ℤ, A * (α * r) ≤ |((b - a : ℤ) : ℝ)| →
        |covariance (prof r a) (prof r b) P| ≤ κ * Mu α K r ^ 2 := by
  set G : ℝ := (⌈54 / κ⌉₊ : ℝ) + 1 with hGdef
  have hG1 : 1 ≤ G := by
    have := Nat.cast_nonneg (α := ℝ) ⌈54 / κ⌉₊
    linarith
  have hGκ : 54 / κ ≤ G := by
    have := Nat.le_ceil (54 / κ)
    linarith
  refine ⟨max 1 (G ^ 2 / κ), le_max_left _ _, fun α P _ ε K T E r hr hT A hA a b hab => ?_⟩
  have hcP := E.clocks
  have hα := E.pos
  set v := v0 P with hv
  set M := Mu α K r with hMdef
  have h1 : 1 ≤ (α:ℝ) * r := le_trans (le_max_left _ _) hr
  have hrG : G ^ 2 / κ ≤ (α:ℝ) * r := le_trans (le_max_right _ _) hr
  have hr0 : 0 < (α:ℝ) * r := by linarith
  have hM1 : 1 ≤ M := E.scale_ge h1
  have hM : 0 < M := by linarith
  set k : ℕ := ⌈200 * ((α:ℝ) * r)⌉₊ with hkdef
  have hk1 : 200 * ((α:ℝ) * r) ≤ k := Nat.le_ceil _
  have hk2 : (k:ℝ) < 200 * ((α:ℝ) * r) + 1 := Nat.ceil_lt_add_one (by positivity)
  set L := G * M with hLdef
  have hL : 0 < L := mul_pos (by linarith) hM
  have hdis := ball_disjoint (r := age α r) (by rw [age_coe]; exact h1)
    (by rw [age_coe]; exact hk2) hA (by rw [age_coe]; exact hab)
  set c : ℝ := r * v with hc
  have pE := far_prob hcP h1 a (k := k) (by linarith)
  have pF := far_prob hcP h1 b (k := k) (by linarith)
  have hcov := cov_trunc (μ := P) (X := fun f => prof r a f - c) (Y := fun f => prof r b f - c)
    (A := fun f => clipB L (tprof r a k f - c)) (B := fun f => clipB L (tprof r b k f - c))
    hL hM ((prof_meas r a).sub_const c) ((prof_meas r b).sub_const c)
    ((clipB_meas L).comp ((tprof_meas r a k).sub_const c))
    ((clipB_meas L).comp ((tprof_meas r b k).sub_const c))
    (measurableSet_toMeasurable _ _) (measurableSet_toMeasurable _ _)
    (cprof_pow_int hcP hα r a) (cprof_pow_int hcP hα r b)
    (cprof_moment E h1 hT a) (cprof_moment E h1 hT b)
    (tprof_indep (φ := fun x => clipB L (x - c)) (ψ := fun x => clipB L (x - c)) hcP hdis
      ((clipB_meas L).comp (measurable_id.sub_const c))
      ((clipB_meas L).comp (measurable_id.sub_const c)))
    (fun _ => abs_clipB hL.le _) (fun _ => abs_clipB hL.le _)
    (dev_bound hcP hL a) (dev_bound hcP hL b) pE pF
  have hcv : covariance (prof r a) (prof r b) P =
      covariance (fun f => prof r a f - c) (fun f => prof r b f - c) P := by
    rw [covariance_sub_const_left (prof_int hcP hα r a),
      covariance_sub_const_right (prof_int hcP hα r b)]
  rw [hcv]
  exact hcov.trans (final_arith hG1 hGκ hκ hM hLdef hr0 rfl hrG)

end TetrominoDeposition.Mix.Edge
