/-
Le Chen. The edge chord, module 8: the mean, δ_r = r v − E f_r(0) = o(M_r), the "Moreover" of
L:power-edge-pair. Book, Chapter 14 (statement, setup).

Main statement (physical units: v(u) = v0 + α|u|, M = M_r = K(T) r^{1/16}, f_r = `flat`; the
threshold r₀ depends on θ, the law and α only, and is uniform in the horizon T ≥ r; the velocity
is the law's velocity, the same on Ω and on its film model, `velocity_model`):

  theorem edge_mean (hc : MarkedClocks α P N B) (hα : 0 < (α:ℝ))
      (hedge : ∀ u, velocity P N (marks ∘ B) u = velocity P N (marks ∘ B) 0 + α * |u|)
      {θ : ℝ} (hθ : 0 < θ) :
      ∃ r₀ : ℝ, ∀ r : Time, r₀ ≤ r → ∀ T : ℝ, (r:ℝ) ≤ T →
        0 ≤ (r:ℝ) * velocity P N (marks ∘ B) 0 - ∫ ω, flat N B r 0 ω ∂P ∧
        (r:ℝ) * velocity P N (marks ∘ B) 0 - ∫ ω, flat N B r 0 ω ∂P ≤
          θ * Mr P N B (velocity P N (marks ∘ B) 0) T r

"Take 0 < ε < 1/4 and reserve a final interval of duration εr. At the end of the first
interval select the highest site within εr/200 of zero. Its expected excess over (1−ε)rv is at
least −o(M_r) by E:power-edge-box on a fixed smaller box, and the p-norm of this excess is at
most 2M_r. By E:power-edge-pair we can join that site to zero at cost at most C_η ε^a M_r
except with probability at most η. On failure charge Y_r for the full score and the lost
positive excess for the first interval. By E:power-bias and Hölder's inequality, 0 ≤ limsup
sup_{T≥r} δ_r/M_r ≤ C_η ε^a + 3η^{1−1/p}." Here the first interval is [0, (1−ε)r], the box is
the ⌊ρ s⌋ + 1 sites left of 0 with ρ = αε/240 (inside the physical join range αεr/120), the
selected site is `amax`, and the join runs on the later film, independent of the earlier one
(`split_film`). Hölder's inequality is replaced by the split W ≤ cM + M (W/M)^p / c^{p−1}
(`tail_split`).
-/
module

public import TetrominoDeposition.Cell.Edge.MeanTools

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace TetrominoDeposition.Cell.Edge

open Graphical
open Chord

/-! ### The join event on the later film -/

section Film

variable {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]

/-- A path from k at time 0 to 0 at time r' of weight at least r' v0 − C M'. -/
def joinSet (v0 C M' : ℝ) (r' : Time) (k : ℤ) : Set Film :=
  {G | ∃ q : ℤ, probe (initialWindow r') k 0 q (tape (early r' G)) ∧ (r':ℝ) * v0 - C * M' ≤ q}

lemma joinSet_meas (v0 C M' : ℝ) (r' : Time) (k : ℤ) : MeasurableSet (joinSet v0 C M' r' k) := by
  have e : joinSet v0 C M' r' k = ⋃ q : ℤ,
      early r' ⁻¹' {G | probe (initialWindow r') k 0 q (tape G)} ∩
        {_G | (r':ℝ) * v0 - C * M' ≤ q} := by
    ext G; simp [joinSet]
  rw [e]
  exact MeasurableSet.iUnion fun q =>
    ((early_meas r') (probe_film_meas _ _ _ _)).inter (MeasurableSet.const _)

/-- The join event of E:power-edge-pair, read on films, fails with mass at most η. -/
lemma joinSet_compl (hcρ : MarkedClocks α ρ frames flags) {v0 C M' η : ℝ} (hη : 0 ≤ η)
    {r' : Time} {k : ℤ}
    (h : 1 - η ≤ ρ.real {G | ∃ q : ℤ, passage (frames G) (marks (flags G)) 0 r' k 0 = ↑q ∧
      (r':ℝ) * v0 - C * M' ≤ q}) :
    ρ (joinSet v0 C M' r' k)ᶜ ≤ ENNReal.ofReal η := by
  set E := {G | ∃ q : ℤ, passage (frames G) (marks (flags G)) 0 r' k 0 = ↑q ∧
      (r':ℝ) * v0 - C * M' ≤ q}
  have hsub : E ⊆ joinSet v0 C M' r' k ∪ {G | ¬ readyFilm G} := by
    intro G hG
    by_cases hr : readyFilm G
    · left
      obtain ⟨q, hq, hqv⟩ := hG
      refine ⟨q, (probe_early_iff hr r' k 0 q).mpr ?_, hqv⟩
      rw [flags_marks G, hq]
    · right; exact hr
  have h0 : ρ {G | ¬ readyFilm G} = 0 := ae_iff.mp (film_ready hcρ)
  have hle : ρ E ≤ ρ (joinSet v0 C M' r' k) :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [h0, add_zero]))
  have hle' : ρ.real E ≤ ρ.real (joinSet v0 C M' r' k) :=
    ENNReal.toReal_mono (measure_ne_top _ _) hle
  have hc := probReal_compl_eq_one_sub (μ := ρ) (joinSet_meas v0 C M' r' k)
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hη, ← measureReal_def, hc]
  linarith

/-- The pairs (earlier film, later film) on which the join from the best site fails. -/
def failPairs (v0 C M' : ℝ) (s r' : Time) (n : ℕ) (a : ℤ) : Set (Film × Film) :=
  {p | p.2 ∈ (joinSet v0 C M' r' (amax s a n p.1))ᶜ}

lemma failPairs_meas (v0 C M' : ℝ) (s r' : Time) (n : ℕ) (a : ℤ) :
    MeasurableSet (failPairs v0 C M' s r' n a) :=
  meas_dep_set (K := fun p : Film × Film => amax s a n p.1) ((amax_meas s a n).comp measurable_fst)
    (S := fun k => {p : Film × Film | p.2 ∈ (joinSet v0 C M' r' k)ᶜ})
    fun k => measurable_snd (joinSet_meas v0 C M' r' k).compl

/-- The bad films: not ready, or the join from the best site of the earlier film fails on the
later film. -/
def badFilms (ρ : Measure Film) (v0 C M' : ℝ) (s r' : Time) (n : ℕ) (a : ℤ) : Set Film :=
  toMeasurable ρ {f | ¬ readyFilm f} ∪ separate s ⁻¹' failPairs v0 C M' s r' n a

omit [IsProbabilityMeasure ρ] in
lemma badFilms_meas (v0 C M' : ℝ) (s r' : Time) (n : ℕ) (a : ℤ) :
    MeasurableSet (badFilms ρ v0 C M' s r' n a) :=
  (measurableSet_toMeasurable _ _).union
    ((separate_meas s) (failPairs_meas v0 C M' s r' n a))

/-- Fresh clocks: the best site is read before s, the join after s. -/
lemma badFilms_mass (hcρ : MarkedClocks α ρ frames flags) {v0 C M' η : ℝ} {s r' : Time}
    {n : ℕ} {a : ℤ}
    (hk : ∀ k ∈ Finset.Icc a (a + n), ρ (joinSet v0 C M' r' k)ᶜ ≤ ENNReal.ofReal η) :
    ρ (badFilms ρ v0 C M' s r' n a) ≤ ENNReal.ofReal η := by
  have h0 : ρ (toMeasurable ρ {f | ¬ readyFilm f}) = 0 := by
    rw [measure_toMeasurable]; exact ae_iff.mp (film_ready hcρ)
  have hsl : ∀ e : Film, ρ (Prod.mk e ⁻¹' failPairs v0 C M' s r' n a) ≤ ENNReal.ofReal η := by
    intro e
    have he : Prod.mk e ⁻¹' failPairs v0 C M' s r' n a =
        (joinSet v0 C M' r' (amax s a n e))ᶜ := by
      ext G; simp only [failPairs, Set.mem_preimage, Set.mem_ofPred_eq]
    rw [he]
    exact hk _ (amax_mem s a n e)
  have h1 : ρ (separate s ⁻¹' failPairs v0 C M' s r' n a) ≤ ENNReal.ofReal η :=
    slice_bound (split_film hcρ s) (failPairs_meas v0 C M' s r' n a) hsl
  exact (measure_union_le _ _).trans (by rw [h0, zero_add]; exact h1)

omit [IsProbabilityMeasure ρ] in
/-- The pointwise bound on a ready film. -/
lemma mean_point {v0 C M' M c : ℝ} {s r' r : Time} (hsr : s + r' = r) {n : ℕ} {a : ℤ}
    (hsub : Finset.Icc a (a + n) ⊆ sites s) (hC : 0 ≤ C * M') (hM : 0 < M) (hc : 1 ≤ c)
    {f : Film} (hf : readyFilm f) :
    (r:ℝ) * v0 - flat frames flags r 0 f ≤
      -Jmax s (s * v0) n a (early s f) + C * M' +
        2 * c * M * (badFilms ρ v0 C M' s r' n a).indicator 1 f +
        M / c ^ 79 * ((Xr frames flags v0 s f / M) ^ pe + (Yr frames flags v0 r f / M) ^ pe) := by
  set Z := Jmax s (s * v0) n a (early s f)
  have hX0 := Xr_nonneg (N := frames) (B := flags) v0 s f
  have hY0 := Yr_nonneg (N := frames) (B := flags) v0 r f
  have hδY : (r:ℝ) * v0 - flat frames flags r 0 f ≤ Yr frames flags v0 r f := le_max_left _ _
  have hZX : Z ≤ Xr frames flags v0 s f := by
    simp only [Z]
    rw [Jmax_early hf (tape_eq f)]
    refine Finset.sup'_le _ _ fun y hy => ?_
    exact (le_max_left _ _).trans (Finset.le_sup' (fun y => max (flat frames flags s y f - s * v0) 0)
      (hsub hy))
  refine point_alg hX0 hY0 hC hM hc hδY hZX ?_
  by_cases hb : f ∈ badFilms ρ v0 C M' s r' n a
  · right; simp [Set.indicator_of_mem hb]
  · left
    refine ⟨by simp [Set.indicator_of_notMem hb], ?_⟩
    have hb2 : separate s f ∉ failPairs v0 C M' s r' n a := fun h => hb (Or.inr h)
    simp only [failPairs, separate, Set.mem_ofPred_eq, Set.mem_compl_iff, not_not] at hb2
    obtain ⟨q, hq, hqv⟩ := hb2
    have hj := flat_join hf hq
    rw [hsr, pathTop_early hf, pathTop_early hf] at hj
    have hflat : flat frames flags r 0 f =
        lineScore (frames f) f.val.2 0 (initialWindow r) .output 0 := by
      rw [flags_marks f]; rfl
    have hZ : Z = lineScore (frames f) f.val.2 (amax s a n (early s f)) (initialWindow s) .output 0
        - s * v0 := by rw [← pathTop_early hf]; exact Jmax_amax _ _ _ _ _
    have hr : (r:ℝ) = s + r' := by rw [← hsr, NNReal.coe_add]
    rw [hflat]
    rw [hr]
    linarith

/-- The mean at fixed parameters: the join at r' from every site of the box, and the box mean
at s. -/
lemma mean_fixed (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ))
    {s r' r : Time} (hsr : s + r' = r) (hs1 : 1 ≤ (s:ℝ)) {T : ℝ} (hrT : (r:ℝ) ≤ T)
    {n : ℕ} {a : ℤ} (hsub : Finset.Icc a (a + n) ⊆ sites s) {C η c ξ : ℝ} (hC : 0 ≤ C)
    (hη : 0 ≤ η) (hc : 1 ≤ c) (hξ : 0 ≤ ξ)
    (hpair : ∀ k ∈ Finset.Icc a (a + n), 1 - η ≤ ρ.real {G | ∃ q : ℤ,
      passage (frames G) (marks (flags G)) 0 r' k 0 = ↑q ∧
      (r':ℝ) * velocity ρ frames (marks ∘ flags) 0 -
        C * Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r' ≤ q})
    (hbox : -(ξ * Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T s) ≤
      ∫ f, (Finset.Icc a (a + n)).sup' (icc_ne a _)
        (fun y => flat frames flags s y f - s * velocity ρ frames (marks ∘ flags) 0) ∂ρ) :
    (r:ℝ) * velocity ρ frames (marks ∘ flags) 0 - ∫ f, flat frames flags r 0 f ∂ρ ≤
      ξ * Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r +
      C * Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r' +
      2 * c * Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r * η +
      2 * Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r / c ^ 79 := by
  set v0 := velocity ρ frames (marks ∘ flags) 0
  set M := Mr ρ frames flags v0 T r
  set M' := Mr ρ frames flags v0 T r'
  set Ms := Mr ρ frames flags v0 T s
  have hsr' : (r:ℝ) = s + r' := by rw [← hsr, NNReal.coe_add]
  have hr1 : 1 ≤ (r:ℝ) := by rw [hsr']; linarith [r'.coe_nonneg]
  have hsr_le : (s:ℝ) ≤ r := by rw [hsr']; linarith [r'.coe_nonneg]
  have hK : 1 ≤ Kh ρ frames flags v0 T := le_max_left _ _
  have hM : 0 < M := mul_pos (by linarith) (Real.rpow_pos_of_pos (by linarith) _)
  have hM' : 0 ≤ M' := mul_nonneg (by linarith) (Real.rpow_nonneg (NNReal.coe_nonneg _) _)
  have hMs0 : 0 ≤ Ms := mul_nonneg (by linarith) (Real.rpow_nonneg (NNReal.coe_nonneg _) _)
  have hMs : Ms ≤ M := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (NNReal.coe_nonneg _) hsr_le (by norm_num [ae])) (by linarith)
  -- the moments
  have hXm : ∫ f, |Xr frames flags v0 s f| ^ pe ∂ρ ≤ M ^ pe := by
    have h := moment_le_of_pnorm_le (pnorm_le_Mr hcρ hα hs1 (hsr_le.trans hrT)).1
    rw [Real.toNNReal_coe] at h
    exact h.trans (pow_le_pow_left₀ hMs0 hMs pe)
  have hYm : ∫ f, |Yr frames flags v0 r f| ^ pe ∂ρ ≤ M ^ pe := by
    have h := moment_le_of_pnorm_le (pnorm_le_Mr hcρ hα hr1 hrT).2
    rwa [Real.toNNReal_coe] at h
  -- the bad films
  have hk : ∀ k ∈ Finset.Icc a (a + n), ρ (joinSet v0 C M' r' k)ᶜ ≤ ENNReal.ofReal η :=
    fun k hk => joinSet_compl hcρ hη (hpair k hk)
  have hBad : ρ.real (badFilms ρ v0 C M' s r' n a) ≤ η := by
    have h := badFilms_mass (s := s) hcρ hk
    rw [measureReal_def]
    exact (ENNReal.toReal_le_of_le_ofReal hη h)
  -- the box quantity
  have hZae : (fun f => (Finset.Icc a (a + n)).sup' (icc_ne a _)
      (fun y => flat frames flags s y f - s * v0)) =ᵐ[ρ]
      fun f => Jmax s (s * v0) n a (early s f) := by
    filter_upwards [film_ready hcρ] with f hf
    exact (Jmax_early hf (tape_eq f) s (s * v0) n a).symm
  have hZ : Integrable (fun f => Jmax s (s * v0) n a (early s f)) ρ :=
    (imax_int hcρ hα s a n).congr hZae
  have hZI : -(ξ * Ms) ≤ ∫ f, Jmax s (s * v0) n a (early s f) ∂ρ := by
    rw [← integral_congr_ae hZae]; exact hbox
  -- the shortfall
  have hflat : Integrable (flat frames flags r 0) ρ := by
    have h := (flat_int hcρ hα r 0).add (integrable_const ((r:ℝ) * v0))
    refine h.congr (ae_of_all _ fun f => ?_)
    exact sub_add_cancel _ _
  have hδ : Integrable (fun f => (r:ℝ) * v0 - flat frames flags r 0 f) ρ :=
    (integrable_const _).sub hflat
  have hδI : ∫ f, ((r:ℝ) * v0 - flat frames flags r 0 f) ∂ρ =
      (r:ℝ) * v0 - ∫ f, flat frames flags r 0 f ∂ρ := by
    rw [integral_sub (integrable_const _) hflat, integral_const, probReal_univ, one_smul]
  have hpt : ∀ᵐ f ∂ρ, (r:ℝ) * v0 - flat frames flags r 0 f ≤
      -Jmax s (s * v0) n a (early s f) + C * M' +
        2 * c * M * (badFilms ρ v0 C M' s r' n a).indicator 1 f +
        M / c ^ 79 * ((Xr frames flags v0 s f / M) ^ pe + (Yr frames flags v0 r f / M) ^ pe) := by
    filter_upwards [film_ready hcρ] with f hf
    exact mean_point hsr hsub (mul_nonneg hC hM') hM hc hf
  have hfin := integral_split (badFilms_meas v0 C M' s r' n a) hM hc hδ hZ
    (Xr_pow_int hcρ hα s) (Yr_pow_int hcρ hα r) (fun f => Xr_nonneg v0 s f)
    (fun f => Yr_nonneg v0 r f) hpt hXm hYm hBad
  rw [hδI] at hfin
  have h1 : ξ * Ms ≤ ξ * M := mul_le_mul_of_nonneg_left hMs hξ
  have e : 2 * c * M * η = 2 * c * M * η := rfl
  linarith

/-- The mean on the film model: for θ > 0 there is r₀ such that, for r ≥ r₀ and every horizon
T ≥ r, r v0 − E f_r(0) ≤ θ M_r. -/
theorem mean_film (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ))
    (hedge : ∀ u, velocity ρ frames (marks ∘ flags) u =
      velocity ρ frames (marks ∘ flags) 0 + α * |u|)
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ r₀ : ℝ, ∀ r : Time, r₀ ≤ r → ∀ T : ℝ, (r:ℝ) ≤ T →
      (r:ℝ) * velocity ρ frames (marks ∘ flags) 0 - ∫ f, flat frames flags r 0 f ∂ρ ≤
        θ * Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r := by
  set v0 := velocity ρ frames (marks ∘ flags) 0
  -- the split level c and the failure probability η
  set c : ℝ := max 1 (8 / θ) with hcdef
  have hc1 : 1 ≤ c := le_max_left _ _
  have hc0 : 0 < c := by linarith
  have hc8 : 8 ≤ θ * c := by
    have := le_max_right 1 (8 / θ); rw [div_le_iff₀ hθ] at this; linarith
  set η : ℝ := θ / (8 * c) with hηdef
  have hη : 0 < η := by positivity
  obtain ⟨C, r₁, hC, hpair⟩ := edge_pair hcρ hα hedge hη
  -- the reserved fraction ε and the box
  set ε : ℝ := min (1 / 2) ((θ / (4 * C)) ^ 16) with hεdef
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε2 : ε ≤ 1 / 2 := min_le_left _ _
  have hεa : C * ε ^ ae ≤ θ / 4 := by
    have h1 : ε ^ ae ≤ ((θ / (4 * C)) ^ 16) ^ ae :=
      Real.rpow_le_rpow hε0.le (min_le_right _ _) (by norm_num [ae])
    have h2 : ((θ / (4 * C)) ^ 16) ^ ae = θ / (4 * C) := by
      have e : ae = ((16 : ℕ) : ℝ)⁻¹ := by norm_num [ae]
      rw [e]; exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
    rw [h2] at h1
    calc C * ε ^ ae ≤ C * (θ / (4 * C)) := mul_le_mul_of_nonneg_left h1 hC.le
      _ = θ / 4 := by field_simp
  have hα1 : (α:ℝ) ≤ 1 := α.2.2
  set ρb : ℝ := α * ε / 240 with hρbdef
  have hρb0 : 0 < ρb := by positivity
  have hρb : ρb < 1 / 16 := by
    have : (α:ℝ) * ε ≤ 1 * (1 / 2) := mul_le_mul hα1 hε2 hε0.le zero_le_one
    rw [hρbdef]; linarith
  set ξ : ℝ := min (θ / 4) (1 / 2) with hξdef
  have hξ0 : 0 < ξ := lt_min (by positivity) (by norm_num)
  have hξ1 : ξ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨t₀, hbox⟩ := box_mean hcρ hα hedge hρb0 hρb hξ0 hξ1
  refine ⟨max (max 2 (2 * t₀)) (r₁ / ε), fun r hr T hrT => ?_⟩
  have hr2 : 2 ≤ (r:ℝ) := (le_max_left _ _).trans ((le_max_left _ _).trans hr)
  have hrt : 2 * t₀ ≤ (r:ℝ) := (le_max_right _ _).trans ((le_max_left _ _).trans hr)
  have hrr : r₁ / ε ≤ (r:ℝ) := (le_max_right _ _).trans hr
  have hr0 : 0 ≤ (r:ℝ) := r.coe_nonneg
  -- the two durations
  set r' : Time := ⟨ε * r, by positivity⟩
  set s : Time := ⟨(1 - ε) * r, mul_nonneg (by linarith) hr0⟩
  have hr'c : (r':ℝ) = ε * r := rfl
  have hsc : (s:ℝ) = (1 - ε) * r := rfl
  have hsr : s + r' = r := NNReal.eq (by rw [NNReal.coe_add, hsc, hr'c]; ring)
  have hs_half : (r:ℝ) / 2 ≤ s := by rw [hsc]; nlinarith
  have hs1 : 1 ≤ (s:ℝ) := by linarith
  have hsr_le : (s:ℝ) ≤ r := by rw [hsc]; nlinarith
  have hr'1 : r₁ ≤ (r':ℝ) := by rw [hr'c]; rwa [div_le_iff₀ hε0, mul_comm] at hrr
  -- the box of sites left of 0
  set n : ℕ := ⌊ρb * s⌋₊ with hndef
  set a : ℤ := -(n : ℤ) with hadef
  have han : a + n = 0 := by rw [hadef]; ring
  have hn : (n : ℝ) ≤ ρb * s := Nat.floor_le (by positivity)
  have hnr : (n : ℝ) ≤ α * (r':ℝ) / 120 := by
    have h1 : ρb * s ≤ ρb * r := mul_le_mul_of_nonneg_left hsr_le hρb0.le
    have h2 : ρb * r ≤ α * (r':ℝ) / 120 := by
      rw [hr'c, hρbdef]
      have : 0 ≤ (α:ℝ) * ε * r := by positivity
      nlinarith
    linarith
  have hsub : Finset.Icc a (a + n) ⊆ sites s := by
    intro y hy
    have hns : n ≤ ⌊(s:ℝ)⌋₊ := by
      refine Nat.floor_le_floor ?_
      have : ρb ≤ 1 := by linarith
      nlinarith [s.coe_nonneg]
    rw [Finset.mem_Icc, han] at hy
    simp only [sites, Finset.mem_Icc]
    omega
  have hpair' : ∀ k ∈ Finset.Icc a (a + n), 1 - η ≤ ρ.real {G | ∃ q : ℤ,
      passage (frames G) (marks (flags G)) 0 r' k 0 = ↑q ∧
      (r':ℝ) * v0 - C * Mr ρ frames flags v0 T r' ≤ q} := by
    intro k hk
    rw [Finset.mem_Icc, han] at hk
    refine hpair r' hr'1 T ((le_of_eq hr'c).trans (by nlinarith)) k ?_
    have hk1 : -(n:ℝ) ≤ k := by
      have : -(n:ℤ) ≤ k := by rw [← hadef]; exact hk.1
      exact_mod_cast this
    have hk2 : (k:ℝ) ≤ 0 := by exact_mod_cast hk.2
    rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n]
  have hbox' := (hbox s (by linarith) T (hsr_le.trans hrT) a).2
  have hfix := mean_fixed hcρ hα hsr hs1 hrT hsub hC.le hη.le hc1 hξ0.le hpair' hbox'
  -- collect the four terms
  set M := Mr ρ frames flags v0 T r
  have hK : 1 ≤ Kh ρ frames flags v0 T := le_max_left _ _
  have hM : 0 < M := mul_pos (by linarith) (Real.rpow_pos_of_pos (by linarith) _)
  have hM' : Mr ρ frames flags v0 T r' = ε ^ ae * M := by
    simp only [Mr, M, hr'c]
    rw [Real.mul_rpow hε0.le hr0]; ring
  rw [hM'] at hfix
  have t1 : ξ * M ≤ θ / 4 * M := mul_le_mul_of_nonneg_right (min_le_left _ _) hM.le
  have t2 : C * (ε ^ ae * M) ≤ θ / 4 * M := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hεa hM.le
  have t3 : 2 * c * M * η = θ / 4 * M := by rw [hηdef]; field_simp; ring
  have t4 : 2 * M / c ^ 79 ≤ θ / 4 * M := by
    have h79 : c ≤ c ^ 79 := le_self_pow₀ hc1 (by norm_num)
    have h1 : 2 / c ^ 79 ≤ 2 / c := div_le_div_of_nonneg_left (by norm_num) hc0 h79
    have h2 : 2 / c ≤ θ / 4 := by rw [div_le_iff₀ hc0]; linarith
    calc 2 * M / c ^ 79 = 2 / c ^ 79 * M := by ring
      _ ≤ θ / 4 * M := mul_le_mul_of_nonneg_right (h1.trans h2) hM.le
  linarith

end Film

/-! ### The mean on Ω -/

section Omega

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

/-- ("Moreover") and: under the edge profile v(u) = v0 + α|u|, δ_r = r v0 − E f_r(0) = o(M_r),
uniformly in the horizon T ≥ r, and δ_r ≥ 0 (E:power-bias). -/
theorem edge_mean (hc : MarkedClocks α P N B) (hα : 0 < (α:ℝ))
    (hedge : ∀ u, velocity P N (marks ∘ B) u = velocity P N (marks ∘ B) 0 + α * |u|)
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ r₀ : ℝ, ∀ r : Time, r₀ ≤ r → ∀ T : ℝ, (r:ℝ) ≤ T →
      0 ≤ (r:ℝ) * velocity P N (marks ∘ B) 0 - ∫ ω, flat N B r 0 ω ∂P ∧
      (r:ℝ) * velocity P N (marks ∘ B) 0 - ∫ ω, flat N B r 0 ω ∂P ≤
        θ * Mr P N B (velocity P N (marks ∘ B) 0) T r := by
  obtain ⟨ρ, hρ, hcρ, g, hg, htape⟩ := build_model hc
  have hv := velocity_model hc hcρ
  have hedgeρ : ∀ u, velocity ρ frames (marks ∘ flags) u =
      velocity ρ frames (marks ∘ flags) 0 + α * |u| := by
    intro u; rw [← hv]; exact hedge u
  obtain ⟨r₀, hr₀⟩ := mean_film hcρ hα hedgeρ hθ
  obtain ⟨C₁, -, hdef⟩ := scoreDeficit α hα 0 le_rfl
  refine ⟨r₀, fun r hr T hrT => ⟨?_, ?_⟩⟩
  · exact ((hdef Ω P N B hc 0 (by simp) 0 r).2).1
  · rw [hv, Mr_model hcρ hg htape, flat_mean_model hcρ hg htape]
    exact hr₀ r hr T hrT

end Omega

end TetrominoDeposition.Cell.Edge
