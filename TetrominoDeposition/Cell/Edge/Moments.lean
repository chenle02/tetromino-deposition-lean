/-
Le Chen. The edge chord, module 12 (moments), part 6: the four statements of module 12 (Book,
Chapter 14), assembled from parts 1–5.

(1) `x_prob`: X_r / M_r → 0 in probability, uniformly in T ≥ r. Split [0, r] at s = (1 − ε) r
with r' = ε r. Outside the reach event of [s, r] (`reachBad_le`, exp(−√(ε r)) against 2r + 1
sites), X_r ≤ A + X_last (`Xr_le_two`). The last interval costs nbox · (2/b)^80 ε^5 ≤ 3 (2/b)^80 ε^4
(`last_tail'`). A, a box maximum at time s of radius N ≤ 4r, is covered by J = 960/(α ε) + 1 boxes
of radius ⌊α r'/120⌋ (`cover_le`); on each, the joins of `edge_pair` (η = 1/4, cost C ε^{1/16} M_r
≤ b M_r / 4) give the centre-0 bound (`first0_le`), and Chebyshev with `small_film` closes it.
(2) `y_prob`: Y_r ≤ |f_r(0) − r v| and Chebyshev with `small_film`.
(3) `size_small`: r = m t. X: X_r ≤ Σ_i W_i off the reach event (`Xr_pieces_le`), the moments
of the pieces (`Wp_size`, B = 9m/m^5), their tails from `x_prob` at scale t (`Wp_tail`), the
factorization (`Wp_fac`), `pieces_small`, and the exceptional event (`pieces_bad`, Cauchy–Schwarz
in `Xr_bad` against exp(−√t)). Y: Y_r ≤ Σ_j V_j (`Yr_winners_le`), `Vw_size` (B = m^{−5}), the
tails from `y_prob` through the law of V_j (`Vw_law`, `Vw_tail`), the sequential factorization
`Vw_fac` (the joint mixed-term control), and `pieces_small`. m is chosen with 9/m^3 ≤ η^80/2.
(4) `K_bounded`: with η = 1/2, the profile is at most K(T)/2 beyond r₀ and at most the bound of
`size_bdd` before, so K(T) ≤ max 1 K₀. For T < 1 the set is empty and K(T) = max 1 (sSup ∅) = 1.
`small_film_at` is not used (D1).
The cutoffs here are chosen after ρ. They pass to every clock space at the same α because all
such spaces give the same record law (`onto_model` in Cell/FilmModel; `pnorm_X_model`,
`pnorm_Y_model` and `Mr_model` in MeanTools).
-/
module

public import TetrominoDeposition.Cell.Edge.MomentProb

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace TetrominoDeposition.Cell.Edge

open Graphical Chord

/-- A polynomial against exp(−√(c r)). -/
lemma poly_exp_small (k : ℕ) {c : ℝ} (hc : 0 < c) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℝ, ∀ r : ℝ, R ≤ r → (1 + r) ^ k * Real.exp (-Real.sqrt (c * r)) ≤ δ := by
  have hk : (0:ℝ) < (2 / c) ^ k := by positivity
  have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 * k)
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.mp
    (h.eventually (ge_mem_nhds (show (0:ℝ) < δ / (2 / c) ^ k by positivity)))
  refine ⟨max 1 (max U 0 ^ 2 / c), fun r hr => ?_⟩
  have hr1 : 1 ≤ r := le_trans (le_max_left _ _) hr
  have hr2 : max U 0 ^ 2 / c ≤ r := le_trans (le_max_right _ _) hr
  have hcr : 0 ≤ c * r := by positivity
  obtain ⟨u, hu⟩ : ∃ u, u = Real.sqrt (c * r) := ⟨_, rfl⟩
  have hu2 : u ^ 2 = c * r := by rw [hu]; exact Real.sq_sqrt hcr
  have hUu : U ≤ u := by
    have h1 : max U 0 ^ 2 ≤ c * r := by
      have := (div_le_iff₀ hc).mp hr2; linarith
    have h2 : max U 0 ≤ u := by
      rw [hu]; exact (Real.le_sqrt (le_max_right U 0) hcr).mpr h1
    exact le_trans (le_max_left _ _) h2
  have hb : u ^ (2 * k) * Real.exp (-u) ≤ δ / (2 / c) ^ k := hU u hUu
  have hp : (1 + r) ^ k ≤ (2 / c) ^ k * u ^ (2 * k) := by
    rw [pow_mul, hu2, ← mul_pow]
    refine pow_le_pow_left₀ (by linarith) ?_ k
    have e : 2 / c * (c * r) = 2 * r := by field_simp
    rw [e]; linarith
  rw [← hu]
  calc (1 + r) ^ k * Real.exp (-u) ≤ (2 / c) ^ k * u ^ (2 * k) * Real.exp (-u) := by gcongr
    _ = (2 / c) ^ k * (u ^ (2 * k) * Real.exp (-u)) := by ring
    _ ≤ (2 / c) ^ k * (δ / (2 / c) ^ k) := by gcongr
    _ = δ := by field_simp

section Film

variable {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]

/-- Chebyshev with the second moment. -/
lemma cheb_sq {Z : Film → ℝ} (hZ : Integrable (fun f => Z f ^ 2) ρ) {a : ℝ} (ha : 0 < a) :
    ρ.real {f | a ≤ Z f} ≤ (∫ f, Z f ^ 2 ∂ρ) / a ^ 2 := by
  rw [le_div_iff₀ (by positivity)]
  have h : a ^ 2 * ρ.real {f | a ^ 2 ≤ Z f ^ 2} ≤ ∫ f, Z f ^ 2 ∂ρ :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun f => sq_nonneg (Z f)) hZ (a ^ 2)
  have hm : ρ.real {f | a ≤ Z f} ≤ ρ.real {f | a ^ 2 ≤ Z f ^ 2} :=
    measureReal_mono (fun f hf => pow_le_pow_left₀ ha.le hf 2) (measure_ne_top _ _)
  calc ρ.real {f | a ≤ Z f} * a ^ 2 ≤ ρ.real {f | a ^ 2 ≤ Z f ^ 2} * a ^ 2 :=
        mul_le_mul_of_nonneg_right hm (sq_nonneg a)
    _ = a ^ 2 * ρ.real {f | a ^ 2 ≤ Z f ^ 2} := by ring
    _ ≤ _ := h

/-- Monotonicity of ρ.real along an almost sure inclusion. -/
lemma real_mono_ae {A B : Set Film} (h : ∀ᵐ f ∂ρ, f ∈ A → f ∈ B) : ρ.real A ≤ ρ.real B := by
  rw [measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)

/-- The square of the centred flat score is integrable. -/
lemma flat_sq_int (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ)) (r : Time) :
    Integrable (fun f => (flat frames flags r 0 f -
      (r:ℝ) * velocity ρ frames (marks ∘ flags) 0) ^ 2) ρ := by
  refine ((integrable_const (1:ℝ)).add (flat_pow_int hcρ hα r 0)).mono'
    (((flat_aemeas hcρ r 0).sub aemeasurable_const).pow_const 2).aestronglyMeasurable ?_
  refine ae_of_all _ fun f => ?_
  simp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_one_add_pow (abs_nonneg _) (by norm_num [pe])

/-- Module 12. X_r/M_r → 0 in probability, uniformly in T ≥ r. -/
theorem x_prob (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ))
    (hedge : ∀ u, velocity ρ frames (marks ∘ flags) u =
      velocity ρ frames (marks ∘ flags) 0 + α * |u|)
    {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) :
    ∃ r₀ : ℝ, ∀ r : Time, r₀ ≤ r → ∀ T : ℝ, (r:ℝ) ≤ T →
      ρ.real {f | b * Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r ≤
        Xr frames flags (velocity ρ frames (marks ∘ flags) 0) r f} ≤ δ := by
  obtain ⟨V, hV⟩ : ∃ V, V = velocity ρ frames (marks ∘ flags) 0 := ⟨_, rfl⟩
  have hα1 : (α:ℝ) ≤ 1 := α.2.2
  -- the joins (edge_pair with η = 1/4)
  obtain ⟨C, rp, hC, hpair⟩ := edge_pair hcρ hα hedge (η := 1 / 4) (by norm_num)
  -- the constants: ε first, then J, then the small_film level
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (2 / b) ^ pe := ⟨_, rfl⟩
  have hQ0 : 0 < Q := by rw [hQ]; positivity
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = min 1 (min ((b / (4 * C)) ^ 16) (δ / (9 * Q))) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hε]; exact lt_min one_pos (lt_min (by positivity) (by positivity))
  have hε1 : ε ≤ 1 := hε ▸ min_le_left _ _
  have hεC : ε ≤ (b / (4 * C)) ^ 16 := hε ▸ le_trans (min_le_right _ _) (min_le_left _ _)
  have hεQ : ε ≤ δ / (9 * Q) := hε ▸ le_trans (min_le_right _ _) (min_le_right _ _)
  have hCe : C * ε ^ ae ≤ b / 4 := by
    have h1 : ε ^ ae ≤ ((b / (4 * C)) ^ 16 : ℝ) ^ ae :=
      Real.rpow_le_rpow hε0.le hεC (by norm_num [ae])
    have h2 : ((b / (4 * C)) ^ 16 : ℝ) ^ ae = b / (4 * C) := by
      rw [ae, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [h2] at h1
    calc C * ε ^ ae ≤ C * (b / (4 * C)) := by gcongr
      _ = b / 4 := by field_simp
  obtain ⟨J, hJ⟩ : ∃ J : ℝ, J = 960 / ((α:ℝ) * ε) + 1 := ⟨_, rfl⟩
  have hJ0 : 0 < J := by rw [hJ]; positivity
  obtain ⟨rs, hrs⟩ := small_film hcρ hα hedge (ε := δ * b ^ 2 / (64 * J)) (by positivity)
  obtain ⟨Re, hRe⟩ := poly_exp_small 1 hε0 (δ := δ / (12 * Real.exp 1)) (by positivity)
  rw [← hV] at hpair hrs ⊢
  refine ⟨max (max (120 / ((α:ℝ) * ε)) (rp / ε)) (max rs (max Re 1)), fun r hr T hT => ?_⟩
  have hrA : 120 / ((α:ℝ) * ε) ≤ r := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hr
  have hrP : rp / ε ≤ r := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hr
  have hrS : rs ≤ r := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hr
  have hrE : Re ≤ r := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) hr
  have hr1 : (1:ℝ) ≤ r := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) hr
  have hr0 : (0:ℝ) < r := by linarith
  have hαε : 0 < (α:ℝ) * ε := mul_pos hα hε0
  have h120 : 120 ≤ (α:ℝ) * (ε * r) := by
    have := (div_le_iff₀ hαε).mp hrA; linarith
  -- the window: r' = ε r, s = r − r'
  obtain ⟨r', hr'd⟩ : ∃ r' : Time, r' = ε.toNNReal * r := ⟨_, rfl⟩
  have hr'c : (r':ℝ) = ε * r := by rw [hr'd, NNReal.coe_mul, Real.coe_toNNReal _ hε0.le]
  have hr'r : (r':ℝ) ≤ r := by rw [hr'c]; nlinarith
  have hr'le : r' ≤ r := NNReal.coe_le_coe.mp hr'r
  obtain ⟨s, hsd⟩ : ∃ s : Time, s = r - r' := ⟨_, rfl⟩
  have hsr : s + r' = r := by rw [hsd]; exact tsub_add_cancel_of_le hr'le
  have hr'1 : (1:ℝ) ≤ r' := by rw [hr'c]; nlinarith
  have hαr' : 1 ≤ (α:ℝ) * r' := by rw [hr'c]; linarith
  have hn1 : (1:ℝ) ≤ (α:ℝ) * r' / 120 := by rw [hr'c, le_div_iff₀ (by norm_num)]; linarith
  have hrp : rp ≤ (r':ℝ) := by rw [hr'c]; have := (div_le_iff₀ hε0).mp hrP; linarith
  have hr'T : (r':ℝ) ≤ T := le_trans hr'r hT
  -- the scale
  obtain ⟨M, hMd⟩ : ∃ M, M = Mr ρ frames flags V T r := ⟨_, rfl⟩
  have hM : 0 < M := by rw [hMd, hV]; exact Mr_pos' T hr0
  have hM' : Mr ρ frames flags V T r' = ε ^ ae * M := by
    rw [hMd]; unfold Mr; rw [hr'c, Real.mul_rpow hε0.le hr0.le]; ring
  have hCM : C * Mr ρ frames flags V T r' ≤ b * M / 2 / 2 := by
    rw [hM']
    calc C * (ε ^ ae * M) = (C * ε ^ ae) * M := by ring
      _ ≤ b / 4 * M := by gcongr
      _ = b * M / 2 / 2 := by ring
  -- the sizes of the boxes
  obtain ⟨Y, hYd⟩ : ∃ Y : Finset ℤ,
      Y = Icc (-(⌊((s + r' : Time) : ℝ)⌋₊ : ℤ)) ⌊((s + r' : Time) : ℝ)⌋₊ := ⟨_, rfl⟩
  obtain ⟨n, hnd⟩ : ∃ n : ℕ, n = ⌊(α:ℝ) * r' / 120⌋₊ := ⟨_, rfl⟩
  obtain ⟨N, hNd⟩ : ∃ N : ℕ, N = ⌈(r:ℝ) + ((α:ℝ) * r' + r')⌉₊ := ⟨_, rfl⟩
  have hN : (⌊((s + r' : Time) : ℝ)⌋₊ : ℝ) + ((α:ℝ) * r' + r') ≤ N := by
    rw [hsr, hNd]
    have := Nat.floor_le hr0.le
    have := Nat.le_ceil ((r:ℝ) + ((α:ℝ) * r' + r'))
    linarith
  have hN4 : (N:ℝ) ≤ 4 * r := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ (r:ℝ) + ((α:ℝ) * r' + r') by positivity)
    rw [← hNd] at h
    have : (α:ℝ) * r' ≤ r' := mul_le_of_le_one_left (NNReal.coe_nonneg _) hα1
    linarith
  -- (1) the reaches
  have hT1 : ρ.real (reachBad s r' Y ((α:ℝ) * r' + r')) ≤ δ / 3 := by
    refine (reachBad_le hcρ s r' Y hαr' r').trans ?_
    have hcard : (Y.card : ℝ) ≤ 2 * (1 + r) := by
      rw [hYd, card_box, hsr]; push_cast
      have := Nat.floor_le hr0.le; linarith
    have hsq : Real.sqrt ((α:ℝ) * r') ≤ Real.sqrt r' :=
      Real.sqrt_le_sqrt (mul_le_of_le_one_left (NNReal.coe_nonneg _) hα1)
    have hsq0 : 0 < Real.sqrt ((α:ℝ) * r') := Real.sqrt_pos.mpr (by linarith)
    have hex : Real.exp (-(r':ℝ) / Real.sqrt ((α:ℝ) * r')) ≤ Real.exp (-Real.sqrt (ε * r)) := by
      apply Real.exp_le_exp.mpr
      rw [← hr'c, neg_div, neg_le_neg_iff]
      calc Real.sqrt r' = r' / Real.sqrt r' := (Real.div_sqrt).symm
        _ ≤ r' / Real.sqrt ((α:ℝ) * r') := div_le_div_of_nonneg_left (by linarith) hsq0 hsq
    have hR := hRe r hrE
    rw [pow_one] at hR
    have he : 0 < Real.exp 1 := Real.exp_pos 1
    calc 2 * (Y.card : ℝ) * (Real.exp 1 * Real.exp (-(r':ℝ) / Real.sqrt ((α:ℝ) * r')))
        ≤ 2 * (2 * (1 + r)) * (Real.exp 1 * Real.exp (-Real.sqrt (ε * r))) := by gcongr
      _ = 4 * Real.exp 1 * ((1 + r) * Real.exp (-Real.sqrt (ε * r))) := by ring
      _ ≤ 4 * Real.exp 1 * (δ / (12 * Real.exp 1)) := by gcongr
      _ = δ / 3 := by field_simp; ring
  -- (2) the box at time s
  have hT2 : ρ.real {f | b * M / 2 ≤ boxMax s V N 0 f} ≤ δ / 3 := by
    have hk : ∀ k : ℤ, |(k:ℝ)| ≤ n →
        ρ (joinSet V C (Mr ρ frames flags V T r') r' k)ᶜ ≤ ENNReal.ofReal (1 / 4) := by
      intro k hk
      have hk' : |(k:ℝ)| ≤ (α:ℝ) * r' / 120 :=
        le_trans hk (by rw [hnd]; exact Nat.floor_le (by positivity))
      exact joinSet_compl hcρ (by norm_num) (hpair r' hrp T hr'T k hk')
    have h1 := cover_le hcρ s V N n (b * M / 2)
    have h2 := first0_le hcρ hk (s := s) (by positivity) hCM
    rw [hsr] at h2
    have hsf := hrs r hrS T hT
    rw [← hMd] at hsf
    have h3 := cheb_sq (flat_sq_int hcρ hα r) (a := b * M / 2 / 2) (by positivity)
    rw [← hV] at h3
    have h4 : ρ.real {f | b * M / 2 / 2 ≤ flat frames flags r 0 f - (r:ℝ) * V} ≤
        δ / (4 * J) := by
      refine h3.trans ?_
      calc (∫ f, (flat frames flags r 0 f - (r:ℝ) * V) ^ 2 ∂ρ) / (b * M / 2 / 2) ^ 2
          ≤ δ * b ^ 2 / (64 * J) * M ^ 2 / (b * M / 2 / 2) ^ 2 := by gcongr
        _ = δ / (4 * J) := by field_simp; ring
    have hnb : (nbox N n : ℝ) ≤ J := by
      have h := nbox_le' (L := N) (a := n) (R := 4 * r) hn1
        (by rw [hnd]; exact Nat.sub_one_lt_floor _) hN4
      have e : 2 * (4 * (r:ℝ)) / ((α:ℝ) * r' / 120) = 960 / ((α:ℝ) * ε) := by
        rw [hr'c]; field_simp; ring
      rw [e, ← hJ] at h; exact h
    have hp0 : 0 ≤ ρ.real {f | b * M / 2 ≤ boxMax s V n 0 f} := measureReal_nonneg
    calc ρ.real {f | b * M / 2 ≤ boxMax s V N 0 f}
        ≤ nbox N n * ρ.real {f | b * M / 2 ≤ boxMax s V n 0 f} := h1
      _ ≤ J * (4 / 3 * (δ / (4 * J))) := by
          gcongr
          exact h2.trans (mul_le_mul_of_nonneg_left h4 (by norm_num))
      _ = δ / 3 := by field_simp
  -- (3) the last interval
  have hT3 : ρ.real {f | b * M / 2 ≤ boxMax r' V ⌊(r:ℝ)⌋₊ 0 (late s f)} ≤ δ / 3 := by
    have h := last_tail' hcρ hα s hr'1 hr'T hr0 ⌊(r:ℝ)⌋₊ hb
    rw [← hV, ← hMd] at h
    refine h.trans ?_
    have hnb := nbox_le' (L := ⌊(r:ℝ)⌋₊) (a := ⌊(r':ℝ)⌋₊) (R := r) hr'1
      (Nat.sub_one_lt_floor _) (Nat.floor_le hr0.le)
    have e1 : 2 * (r:ℝ) / r' + 1 ≤ 3 / ε := by
      rw [hr'c]
      have e : 2 * (r:ℝ) / (ε * r) = 2 / ε := by field_simp
      rw [e]
      have : 1 ≤ 1 / ε := by rw [le_div_iff₀ hε0]; linarith
      have e2 : 3 / ε = 2 / ε + 1 / ε := by ring
      linarith
    have e2 : ((r':ℝ) / r) ^ 5 = ε ^ 5 := by rw [hr'c]; field_simp
    rw [e2, ← hQ]
    have hε4 : ε ^ 4 ≤ ε := by
      calc ε ^ 4 = ε * ε ^ 3 := by ring
        _ ≤ ε * 1 := by gcongr; exact pow_le_one₀ hε0.le hε1
        _ = ε := by ring
    calc (nbox ⌊(r:ℝ)⌋₊ ⌊(r':ℝ)⌋₊ : ℝ) * Q * ε ^ 5 ≤ 3 / ε * Q * ε ^ 5 := by gcongr; linarith
      _ = 3 * Q * ε ^ 4 := by field_simp
      _ ≤ 3 * Q * ε := by gcongr
      _ ≤ 3 * Q * (δ / (9 * Q)) := by gcongr
      _ = δ / 3 := by field_simp; ring
  -- the union
  have hsub : ∀ᵐ f ∂ρ, f ∈ {f | b * M ≤ Xr frames flags V r f} →
      f ∈ reachBad s r' Y ((α:ℝ) * r' + r') ∪ ({f | b * M / 2 ≤ boxMax s V N 0 f} ∪
        {f | b * M / 2 ≤ boxMax r' V ⌊(r:ℝ)⌋₊ 0 (late s f)}) := by
    filter_upwards [film_ready hcρ] with f hf hX
    have hX' : b * M ≤ Xr frames flags V r f := hX
    by_cases hg : f ∈ reachBad s r' Y ((α:ℝ) * r' + r')
    · exact Or.inl hg
    · right
      have h2 := Xr_le_two hf V s r' hN (hYd ▸ hg)
      rw [hsr] at h2
      by_contra hc
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hc
      linarith [hc.1, hc.2]
  rw [← hMd]
  calc ρ.real {f | b * M ≤ Xr frames flags V r f}
      ≤ ρ.real (reachBad s r' Y ((α:ℝ) * r' + r') ∪ ({f | b * M / 2 ≤ boxMax s V N 0 f} ∪
        {f | b * M / 2 ≤ boxMax r' V ⌊(r:ℝ)⌋₊ 0 (late s f)})) := real_mono_ae hsub
    _ ≤ ρ.real (reachBad s r' Y ((α:ℝ) * r' + r')) +
        (ρ.real {f | b * M / 2 ≤ boxMax s V N 0 f} +
          ρ.real {f | b * M / 2 ≤ boxMax r' V ⌊(r:ℝ)⌋₊ 0 (late s f)}) :=
        (measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _))
    _ ≤ δ / 3 + (δ / 3 + δ / 3) := add_le_add hT1 (add_le_add hT2 hT3)
    _ = δ := by ring
/-- Module 12. Y_r/M_r → 0 in probability, uniformly in T ≥ r. -/
theorem y_prob (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ))
    (hedge : ∀ u, velocity ρ frames (marks ∘ flags) u =
      velocity ρ frames (marks ∘ flags) 0 + α * |u|)
    {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) :
    ∃ r₀ : ℝ, ∀ r : Time, r₀ ≤ r → ∀ T : ℝ, (r:ℝ) ≤ T →
      ρ.real {f | b * Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r ≤
        Yr frames flags (velocity ρ frames (marks ∘ flags) 0) r f} ≤ δ := by
  obtain ⟨V, hV⟩ : ∃ V, V = velocity ρ frames (marks ∘ flags) 0 := ⟨_, rfl⟩
  obtain ⟨r₀, hr₀⟩ := small_film hcρ hα hedge (ε := δ * b ^ 2) (by positivity)
  rw [← hV] at hr₀ ⊢
  refine ⟨max r₀ 1, fun r hr T hT => ?_⟩
  have hr1 : (1:ℝ) ≤ r := le_trans (le_max_right _ _) hr
  have hM : 0 < Mr ρ frames flags V T r := by rw [hV]; exact Mr_pos' T (by linarith)
  have hsf := hr₀ r (le_trans (le_max_left _ _) hr) T hT
  have hint := flat_sq_int hcρ hα r
  rw [← hV] at hint
  have hint' : Integrable (fun f => |flat frames flags r 0 f - r * V| ^ 2) ρ := by
    simpa only [sq_abs] using hint
  have e : ∫ f, |flat frames flags r 0 f - r * V| ^ 2 ∂ρ =
      ∫ f, (flat frames flags r 0 f - r * V) ^ 2 ∂ρ := by simp only [sq_abs]
  calc ρ.real {f | b * Mr ρ frames flags V T r ≤ Yr frames flags V r f}
      ≤ ρ.real {f | b * Mr ρ frames flags V T r ≤ |flat frames flags r 0 f - r * V|} :=
        measureReal_mono (fun f hf => le_trans hf (show max ((r:ℝ) * V - flat frames flags r 0 f) 0
          ≤ |flat frames flags r 0 f - r * V| from max_le
          (by rw [abs_sub_comm]; exact le_abs_self _) (abs_nonneg _))) (measure_ne_top _ _)
    _ ≤ (∫ f, |flat frames flags r 0 f - r * V| ^ 2 ∂ρ) / (b * Mr ρ frames flags V T r) ^ 2 :=
        cheb_sq hint' (by positivity)
    _ ≤ δ * b ^ 2 * Mr ρ frames flags V T r ^ 2 / (b * Mr ρ frames flags V T r) ^ 2 := by
        rw [e]; gcongr
    _ = δ := by field_simp

omit [IsProbabilityMeasure ρ] in
/-- The p-norm from the p-th moment. -/
lemma pnorm_le_of {X : Film → ℝ} (h0 : ∀ f, 0 ≤ X f) {c : ℝ} (hc : 0 ≤ c)
    (h : ∫ f, X f ^ pe ∂ρ ≤ c ^ pe) : pnorm ρ X ≤ c := by
  unfold pnorm
  have e : ∫ f, |X f| ^ pe ∂ρ = ∫ f, X f ^ pe ∂ρ :=
    integral_congr_ae (ae_of_all _ fun f => by simp only [abs_of_nonneg (h0 f)])
  rw [e]
  calc (∫ f, X f ^ pe ∂ρ) ^ (1 / (pe:ℝ)) ≤ (c ^ pe) ^ (1 / (pe:ℝ)) :=
        Real.rpow_le_rpow (integral_nonneg fun f => pow_nonneg (h0 f) _) h (by positivity)
    _ = c := by rw [one_div]; exact Real.pow_rpow_inv_natCast hc (by norm_num [pe])

/-- The law of a winner shortfall, for 0 ≤ ψ ≤ 1: E ψ(V_j) = E ψ(max(tv − fr t (early t f) 0, 0)).
The right side is a measurable representative of Y_t; the two agree almost surely on ready
films (used in `Vw_tail`). -/
theorem Vw_law (hcρ : MarkedClocks α ρ frames flags) (t : Time) (v : ℝ) (c : Bool)
    {m j : ℕ} (hj : j < m) {ψ : ℝ → ℝ} (hψ : Measurable ψ) (h0 : ∀ x, 0 ≤ ψ x)
    (h1 : ∀ x, ψ x ≤ 1) :
    ∫ f, ψ (Vw t v c m j f) ∂ρ = ∫ f, ψ (max (t * v - fr t (early t f) 0) 0) ∂ρ := by
  have hu : ∀ z, Measurable fun G => ψ (max (t * v - fr t G z) 0) := fun z =>
    hψ.comp ((measurable_const.sub (fr_meas t z)).max measurable_const)
  have hi : ∀ z, Integrable (fun G => ψ (max (t * v - fr t G z) 0)) (pastLaw ρ t) := fun z =>
    Integrable.of_bound (hu z).aestronglyMeasurable 1
      (ae_of_all _ fun G => by rw [Real.norm_of_nonneg (h0 _)]; exact h1 _)
  have hshift : ∀ z, ∫ G, ψ (max (t * v - fr t G z) 0) ∂(pastLaw ρ t) =
      ∫ G, ψ (max (t * v - fr t G 0) 0) ∂(pastLaw ρ t) := fun z =>
    fr_shift_pt hcρ t z (ψ := fun x => ψ (max (t * v - x) 0))
      (hψ.comp ((measurable_const.sub measurable_id).max measurable_const))
  have hc : ∀ z, ∫ G, |ψ (max (t * v - fr t G z) 0)| ∂(pastLaw ρ t) ≤
      ∫ G, ψ (max (t * v - fr t G 0) 0) ∂(pastLaw ρ t) := fun z => by
    have e : ∫ G, |ψ (max (t * v - fr t G z) 0)| ∂(pastLaw ρ t) =
        ∫ G, ψ (max (t * v - fr t G z) 0) ∂(pastLaw ρ t) :=
      integral_congr_ae (ae_of_all _ fun G => abs_of_nonneg (h0 _))
    rw [e, hshift z]
  obtain ⟨K, hKd⟩ : ∃ K : Film → ℤ, K = fun H => zch t c (gwin t j H) j := ⟨_, rfl⟩
  have hK : Measurable K := by
    rw [hKd]; exact zch_meas t c (W := fun H => gwin t j H) (fun i => gwin_meas t j i) j
  have hP := wdep_integrable (μ := pastLaw ρ t) (ν := ρ)
    (u := fun z G => ψ (max (t * v - fr t G z) 0)) hu hi hc hK (ψ := fun _ => (1:ℝ))
    measurable_const (fun _ => by simp)
  have hF1 := wdep_meas (u := fun z G => ψ (max (t * v - fr t G z) 0)) hu hK
    (ψ := fun _ => (1:ℝ)) measurable_const
  have hmp := win_split hcρ t hj
  have h1 : ∫ f, ψ (Vw t v c m j f) ∂ρ = ∫ G, ψ (max (t * v - fr t G 0) 0) ∂(pastLaw ρ t) := by
    calc ∫ f, ψ (Vw t v c m j f) ∂ρ
        = ∫ f, (fun _ => (1:ℝ)) (late (cutT t m 0 j) f) *
            (fun z G => ψ (max (t * v - fr t G z) 0)) (K (late (cutT t m 0 j) f))
              (winsAt t m 0 f j) ∂ρ :=
          integral_congr_ae (ae_of_all _ fun f => by
            rw [hKd]; simp only [one_mul]; unfold Vw; rw [zch_late t c hj.le f])
      _ = ∫ p : Film × Film, (fun _ => (1:ℝ)) p.2 *
            (fun z G => ψ (max (t * v - fr t G z) 0)) (K p.2) p.1 ∂((pastLaw ρ t).prod ρ) :=
          mp_integral hmp hF1
      _ = (∫ H, (fun _ => (1:ℝ)) H ∂ρ) * ∫ G, ψ (max (t * v - fr t G 0) 0) ∂(pastLaw ρ t) :=
          fac_prod (Ψ := fun _ => (1:ℝ)) (K := K)
            (u := fun z G => ψ (max (t * v - fr t G z) 0)) hshift hP
      _ = _ := by simp
  rw [h1]
  exact integral_map (early_meas t).aemeasurable (hu 0).aestronglyMeasurable

/-- The tail of a winner shortfall is at most the tail of Y_t. The proof uses the measurable
hull of the event for Y_t. The caller needs only ≤. -/
theorem Vw_tail (hcρ : MarkedClocks α ρ frames flags) (t : Time) (v : ℝ) (c : Bool)
    {m j : ℕ} (hj : j < m) (a : ℝ) :
    ρ.real {f | a ≤ Vw t v c m j f} ≤ ρ.real {f | a ≤ Yr frames flags v t f} := by
  obtain ⟨ψ, hψd⟩ : ∃ ψ : ℝ → ℝ, ψ = (Set.Ici a).indicator 1 := ⟨_, rfl⟩
  have hψ : Measurable ψ := by rw [hψd]; exact measurable_one.indicator measurableSet_Ici
  have h0 : ∀ x, 0 ≤ ψ x := fun x => by
    rw [hψd]; exact Set.indicator_nonneg (fun _ _ => zero_le_one) x
  have h1 : ∀ x, ψ x ≤ 1 := fun x => by
    rw [hψd]; exact Set.indicator_le_self' (fun _ _ => zero_le_one) x
  have hψx : ∀ x, ψ x = if a ≤ x then 1 else 0 := fun x => by
    rw [hψd]; by_cases h : a ≤ x
    · rw [Set.indicator_of_mem (show x ∈ Set.Ici a from h)]; simp [h]
    · rw [Set.indicator_of_notMem (show x ∉ Set.Ici a from h)]; simp [h]
  have hlaw := Vw_law hcρ t v c hj hψ h0 h1
  -- left side
  have hL : ρ.real {f | a ≤ Vw t v c m j f} = ∫ f, ψ (Vw t v c m j f) ∂ρ := by
    rw [← integral_indicator_one (measurableSet_le measurable_const (Vw_meas t v c m j))]
    refine integral_congr_ae (ae_of_all _ fun f => ?_)
    simp only [hψx]
    by_cases h : a ≤ Vw t v c m j f
    · rw [Set.indicator_of_mem (show f ∈ {f | a ≤ Vw t v c m j f} from h)]; simp [h]
    · rw [Set.indicator_of_notMem (show f ∉ {f | a ≤ Vw t v c m j f} from h)]; simp [h]
  -- right side
  obtain ⟨S, hSd⟩ : ∃ S : Set Film, S = {f | a ≤ Yr frames flags v t f} := ⟨_, rfl⟩
  have hR : ∫ f, ψ (max (t * v - fr t (early t f) 0) 0) ∂ρ ≤ ρ.real S := by
    have hm : MeasurableSet (toMeasurable ρ S) := measurableSet_toMeasurable ρ S
    have e : ρ.real S = ∫ f, (toMeasurable ρ S).indicator 1 f ∂ρ := by
      rw [integral_indicator_one hm, measureReal_def, measureReal_def, measure_toMeasurable]
    rw [e]
    refine integral_mono_of_nonneg (ae_of_all _ fun f => h0 _)
      ((integrable_const (1:ℝ)).indicator hm) ?_
    filter_upwards [film_ready hcρ] with f hf
    have ef : fr t (early t f) 0 = flat frames flags t 0 f := by rw [← prof_flat hf]; rfl
    rw [ef, hψx]
    by_cases h : a ≤ max (t * v - flat frames flags t 0 f) 0
    · have hS : f ∈ toMeasurable ρ S := subset_toMeasurable ρ S (by rw [hSd]; exact h)
      rw [Set.indicator_of_mem hS]; simp [h]
    · rw [ite_eq_right_iff.mpr (fun hc => absurd hc h)]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) f
  rw [hL, hlaw, ← hSd]
  exact hR

/-- The exceptional event of the pieces is negligible: for t large and n ≤ 4 m t,
E[1_B X_{mt}^80] ≤ E with B the measurable hull of the reach event. -/
theorem pieces_bad (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ)) {m : ℕ} (hm1 : 1 ≤ m)
    {E : ℝ} (hE0 : 0 < E) :
    ∃ t₀ : ℝ, ∀ t : Time, t₀ ≤ t → ∀ n : ℕ, (n:ℝ) ≤ 4 * m * t →
      ∫ f, (toMeasurable ρ (reachEvent t m n ((α:ℝ) * t + t))).indicator
        (fun f => Xr frames flags (velocity ρ frames (marks ∘ flags) 0) (cut t m) f ^ pe) f ∂ρ
          ≤ E := by
  have hα1 : (α:ℝ) ≤ 1 := α.2.2
  have hm1r : (1:ℝ) ≤ m := by exact_mod_cast hm1
  have hm0 : (0:ℝ) < m := by linarith
  obtain ⟨Cb, hCb0, hCb⟩ := Xr_bad hcρ hα
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 144 * Real.exp 1 * Cb * (m:ℝ) ^ 163 + 1 := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  obtain ⟨Rb, hRb⟩ := poly_exp_small 162 one_pos (δ := E ^ 2 / A) (by positivity)
  refine ⟨max (max 1 (1 / (α:ℝ))) Rb, fun t ht0 n hn4 => ?_⟩
  have ht1 : (1:ℝ) ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht0
  have htA : 1 / (α:ℝ) ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht0
  have htR : Rb ≤ t := le_trans (le_max_right _ _) ht0
  have hαt : 1 ≤ (α:ℝ) * t := by rw [div_le_iff₀ hα] at htA; linarith
  have hαtt : (α:ℝ) * t ≤ t := mul_le_of_le_one_left (NNReal.coe_nonneg _) hα1
  have hrc : ((cut t m : Time) : ℝ) = m * t := cut_coe t m
  have hmt1 : (1:ℝ) ≤ m * t := one_le_mul_of_one_le_of_one_le hm1r ht1
  obtain ⟨Bs, hBs⟩ : ∃ Bs : Set Film,
      Bs = toMeasurable ρ (reachEvent t m n ((α:ℝ) * t + t)) := ⟨_, rfl⟩
  rw [← hBs]
  have hPB : ρ.real Bs ≤ 18 * Real.exp 1 * (m:ℝ) ^ 2 * (1 + t) *
      Real.exp (-Real.sqrt (1 * t)) := by
    rw [hBs, measureReal_def, measure_toMeasurable, ← measureReal_def]
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have hsq : Real.sqrt ((α:ℝ) * t) ≤ Real.sqrt t := Real.sqrt_le_sqrt hαtt
    have hsq0 : 0 < Real.sqrt ((α:ℝ) * t) := Real.sqrt_pos.mpr (by linarith)
    have hex : Real.exp (-(t:ℝ) / Real.sqrt ((α:ℝ) * t)) ≤
        Real.exp (-Real.sqrt (1 * t)) := by
      apply Real.exp_le_exp.mpr
      rw [one_mul, neg_div, neg_le_neg_iff]
      calc Real.sqrt t = t / Real.sqrt t := (Real.div_sqrt).symm
        _ ≤ t / Real.sqrt ((α:ℝ) * t) := div_le_div_of_nonneg_left (by positivity) hsq0 hsq
    have hcard : ((Icc (-(n:ℤ)) n).card : ℝ) ≤ 9 * m * (1 + t) := by
      rw [card_box]; push_cast; linarith
    have hi : ∀ i ∈ range m, ρ.real (reachBad (cut t i) t (Icc (-(n:ℤ)) n) ((α:ℝ) * t + t)) ≤
        18 * Real.exp 1 * m * (1 + t) * Real.exp (-Real.sqrt (1 * t)) := fun i _ => by
      refine (reachBad_le hcρ (cut t i) t _ hαt t).trans ?_
      have he : 0 < Real.exp 1 := Real.exp_pos 1
      calc 2 * ((Icc (-(n:ℤ)) n).card : ℝ) *
            (Real.exp 1 * Real.exp (-(t:ℝ) / Real.sqrt ((α:ℝ) * t)))
          ≤ 2 * (9 * m * (1 + t)) * (Real.exp 1 * Real.exp (-Real.sqrt (1 * t))) := by
            gcongr
        _ = 18 * Real.exp 1 * m * (1 + t) * Real.exp (-Real.sqrt (1 * t)) := by ring
    refine (Finset.sum_le_sum hi).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]; ring
  have hbad := hCb (cut t m) (show MeasurableSet Bs by
    rw [hBs]; exact measurableSet_toMeasurable _ _)
  have hpoly : 4 * (Cb * (2 * ((cut t m : Time) : ℝ) + 1) *
      (1 + ((cut t m : Time) : ℝ)) ^ (2 * pe)) ≤ 8 * Cb * (m:ℝ) ^ 161 * (1 + t) ^ 161 := by
    rw [hrc, show 2 * pe = 160 by norm_num [pe]]
    have h1 : 2 * ((m:ℝ) * t) + 1 ≤ 2 * m * (1 + t) := by linarith
    have h2 : (1 + (m:ℝ) * t) ^ 160 ≤ ((m:ℝ) * (1 + t)) ^ 160 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 160
    calc 4 * (Cb * (2 * ((m:ℝ) * t) + 1) * (1 + (m:ℝ) * t) ^ 160)
        ≤ 4 * (Cb * (2 * m * (1 + t)) * ((m:ℝ) * (1 + t)) ^ 160) := by gcongr
      _ = 8 * Cb * (m:ℝ) ^ 161 * (1 + t) ^ 161 := by ring
  have hRt := hRb t htR
  have hinner : 4 * (Cb * (2 * ((cut t m : Time) : ℝ) + 1) *
      (1 + ((cut t m : Time) : ℝ)) ^ (2 * pe)) * ρ.real Bs ≤ E ^ 2 := by
    calc 4 * (Cb * (2 * ((cut t m : Time) : ℝ) + 1) *
          (1 + ((cut t m : Time) : ℝ)) ^ (2 * pe)) * ρ.real Bs
        ≤ (8 * Cb * (m:ℝ) ^ 161 * (1 + t) ^ 161) *
            (18 * Real.exp 1 * (m:ℝ) ^ 2 * (1 + t) * Real.exp (-Real.sqrt (1 * t))) :=
          mul_le_mul hpoly hPB measureReal_nonneg (by positivity)
      _ = (144 * Real.exp 1 * Cb * (m:ℝ) ^ 163) *
            ((1 + t) ^ 162 * Real.exp (-Real.sqrt (1 * t))) := by ring
      _ ≤ A * ((1 + t) ^ 162 * Real.exp (-Real.sqrt (1 * t))) := by
          gcongr; rw [hA]; linarith
      _ ≤ A * (E ^ 2 / A) := by gcongr
      _ = E ^ 2 := by field_simp
  refine hbad.trans ?_
  calc Real.sqrt (4 * (Cb * (2 * ((cut t m : Time) : ℝ) + 1) *
        (1 + ((cut t m : Time) : ℝ)) ^ (2 * pe)) * ρ.real Bs)
      ≤ Real.sqrt (E ^ 2) := Real.sqrt_le_sqrt hinner
    _ = E := Real.sqrt_sq hE0.le

/-- The tail of a piece from the tail of X_t: ρ{l ≤ W_i / M} ≤ (8m + 1) ρ{l M_t ≤ X_t}. -/
theorem Wp_tail (hcρ : MarkedClocks α ρ frames flags) {T : ℝ} {t : Time} (ht1 : 1 ≤ (t:ℝ))
    {m n : ℕ} (hn4 : (n:ℝ) ≤ 4 * m * t) {M l e : ℝ} (hM : 0 < M) (hl : 0 < l)
    (hMt : Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T t ≤ M)
    (hx : ρ.real {f | l * Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T t ≤
      Xr frames flags (velocity ρ frames (marks ∘ flags) 0) t f} ≤ e / (8 * m + 1)) (i : ℕ) :
    ρ.real {f | l ≤ Wp t (velocity ρ frames (marks ∘ flags) 0) n i f / M} ≤ e := by
  obtain ⟨V, hV⟩ : ∃ V, V = velocity ρ frames (marks ∘ flags) 0 := ⟨_, rfl⟩
  rw [← hV] at hMt hx ⊢
  have e1 : {f | l ≤ Wp t V n i f / M} = Wp t V n i ⁻¹' Set.Ici (l * M) := by
    ext f; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici, le_div_iff₀ hM]
  have e2 : ρ.real (Wp t V n i ⁻¹' Set.Ici (l * M)) =
      ρ.real {f | l * M ≤ boxMax t V n 0 f} := by
    rw [measureReal_def, measureReal_def,
      ← Measure.map_apply (Wp_meas t V n i) measurableSet_Ici, Wp_map hcρ,
      Measure.map_apply (boxMax_meas t V n 0) measurableSet_Ici]
    rfl
  have h3 := cover_le hcρ t V n ⌊(t:ℝ)⌋₊ (l * M)
  have h4 : ρ.real {f | l * M ≤ boxMax t V ⌊(t:ℝ)⌋₊ 0 f} ≤
      ρ.real {f | l * Mr ρ frames flags V T t ≤ Xr frames flags V t f} := by
    refine real_mono_ae ?_
    filter_upwards [film_ready hcρ] with f hf hfx
    have hfx' : l * M ≤ boxMax t V ⌊(t:ℝ)⌋₊ 0 f := hfx
    show l * Mr ρ frames flags V T t ≤ Xr frames flags V t f
    rw [Xr_box hf V t]
    exact le_trans (mul_le_mul_of_nonneg_left hMt hl.le) hfx'
  have hnb : (nbox n ⌊(t:ℝ)⌋₊ : ℝ) ≤ 8 * m + 1 := by
    have h := nbox_le' (L := n) (a := ⌊(t:ℝ)⌋₊) (R := 4 * m * t) ht1
      (Nat.sub_one_lt_floor _) hn4
    have e : 2 * (4 * (m:ℝ) * t) / t + 1 = 8 * m + 1 := by field_simp; ring
    rw [e] at h; exact h
  rw [e1, e2]
  calc ρ.real {f | l * M ≤ boxMax t V n 0 f}
      ≤ nbox n ⌊(t:ℝ)⌋₊ * ρ.real {f | l * M ≤ boxMax t V ⌊(t:ℝ)⌋₊ 0 f} := h3
    _ ≤ (8 * m + 1) * (e / (8 * m + 1)) := by
        gcongr
        exact h4.trans hx
    _ = e := by field_simp

/-- The X moment through the pieces: for r = m t, 1 ≤ t ≤ T and n ≤ 4 m t covering the reach
(the application has m t ≤ T), E X_r^80 ≤ M_r^80 · E(Σ_i W_i / M_r)^80 + E[1_B X_r^80]. -/
theorem Xr_pieces_le (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ)) {T : ℝ} {t : Time}
    (ht1 : 1 ≤ (t:ℝ)) (htT : (t:ℝ) ≤ T) {m n : ℕ} (hm1 : 1 ≤ m) {D : ℝ} (hD0 : 0 ≤ D)
    (hn : (⌊((cut t m : Time) : ℝ)⌋₊ : ℝ) + m * D ≤ n) (hn4 : (n:ℝ) ≤ 4 * m * t) :
    ∫ f, Xr frames flags (velocity ρ frames (marks ∘ flags) 0) (cut t m) f ^ pe ∂ρ ≤
      Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T (cut t m) ^ pe *
        ∫ f, (∑ i ∈ range m, Wp t (velocity ρ frames (marks ∘ flags) 0) n i f /
          Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T (cut t m)) ^ pe ∂ρ +
        ∫ f, (toMeasurable ρ (reachEvent t m n D)).indicator
          (fun f => Xr frames flags (velocity ρ frames (marks ∘ flags) 0) (cut t m) f ^ pe) f
            ∂ρ := by
  obtain ⟨V, hV⟩ : ∃ V, V = velocity ρ frames (marks ∘ flags) 0 := ⟨_, rfl⟩
  have hpe : 1 ≤ pe := by norm_num [pe]
  obtain ⟨M, hMd⟩ : ∃ M, M = Mr ρ frames flags V T (cut t m) := ⟨_, rfl⟩
  have hM : 0 < M := by rw [hMd, hV]; exact Mr_pos' T (by rw [cut_coe]; positivity)
  rw [← hV, ← hMd]
  have hWs := fun i => (Wp_size hcρ hα ht1 htT hm1 hn4 i).1
  simp only [← hV, ← hMd] at hWs
  have hWi : ∀ i, Integrable (fun f => Wp t V n i f ^ pe) ρ := fun i => by
    refine ((hWs i).const_mul (M ^ pe)).congr (ae_of_all _ fun f => ?_)
    simp only
    rw [div_pow]; field_simp
  have hS := sum_pow_int (w := Wp t V n) (fun i f => Wp_nonneg t V n i f)
    (fun i => Wp_meas t V n i) hWi hpe m
  have hXi := Xr_int hcρ hα (cut t m)
  rw [← hV] at hXi
  have hsplit := Xr_split hcρ t V hm1 hD0 hn (measurableSet_toMeasurable ρ _)
    (subset_toMeasurable ρ _) hXi hS
  have hsum : ∫ f, (∑ i ∈ range m, Wp t V n i f) ^ pe ∂ρ =
      M ^ pe * ∫ f, (∑ i ∈ range m, Wp t V n i f / M) ^ pe ∂ρ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun f => ?_)
    simp only
    rw [← Finset.sum_div, div_pow]; field_simp
  rw [← hsum]; exact hsplit

/-- The Y moment through the winners: E Y_r^80 ≤ M^80 · E(Σ_j V_j / M)^80 for r = m t. -/
theorem Yr_winners_le (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ)) (t : Time)
    {m : ℕ} (hm1 : 1 ≤ m) {M : ℝ} (hM : 0 < M) :
    ∫ f, Yr frames flags (velocity ρ frames (marks ∘ flags) 0) (cut t m) f ^ pe ∂ρ ≤
      M ^ pe * ∫ f, (∑ j ∈ range m,
        Vw t (velocity ρ frames (marks ∘ flags) 0) true m j f / M) ^ pe ∂ρ := by
  obtain ⟨V, hV⟩ : ∃ V, V = velocity ρ frames (marks ∘ flags) 0 := ⟨_, rfl⟩
  rw [← hV]
  have hpe : 1 ≤ pe := by norm_num [pe]
  have hVi : ∀ j < m, Integrable (fun f => Vw t V true m j f ^ pe) ρ := fun j hj => by
    have h := Vw_int hcρ hα t true hj; rw [← hV] at h; exact h
  have hSY := sum_pow_int_lt (μ := ρ) (w := Vw t V true m) hpe
    (fun i _ f => Vw_nonneg t V true m i f) (fun i _ => Vw_meas t V true m i) hVi
  have hle : ∫ f, Yr frames flags V (cut t m) f ^ pe ∂ρ ≤
      ∫ f, (∑ j ∈ range m, Vw t V true m j f) ^ pe ∂ρ := by
    refine integral_mono_of_nonneg (ae_of_all _ fun f => pow_nonneg (Yr_nonneg _ _ _) _) hSY ?_
    filter_upwards [ready_all hcρ t m 0] with f hf
    exact pow_le_pow_left₀ (Yr_nonneg _ _ _) (Yr_le_winners hf.1 t V true hm1 hf.2) pe
  have hsum : ∫ f, (∑ j ∈ range m, Vw t V true m j f) ^ pe ∂ρ =
      M ^ pe * ∫ f, (∑ j ∈ range m, Vw t V true m j f / M) ^ pe ∂ρ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun f => ?_)
    simp only
    rw [← Finset.sum_div, div_pow]; field_simp
  rw [← hsum]; exact hle

/-- Module 12. ‖X_r‖_p + ‖Y_r‖_p = o(M_r), uniformly in T ≥ r. -/
theorem size_small (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ))
    (hedge : ∀ u, velocity ρ frames (marks ∘ flags) u =
      velocity ρ frames (marks ∘ flags) 0 + α * |u|)
    {η : ℝ} (hη : 0 < η) :
    ∃ r₀ : ℝ, ∀ r : Time, r₀ ≤ r → ∀ T : ℝ, (r:ℝ) ≤ T →
      pnorm ρ (Xr frames flags (velocity ρ frames (marks ∘ flags) 0) r) ≤
          η * Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r ∧
        pnorm ρ (Yr frames flags (velocity ρ frames (marks ∘ flags) 0) r) ≤
          η * Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r := by
  obtain ⟨V, hV⟩ : ∃ V, V = velocity ρ frames (marks ∘ flags) 0 := ⟨_, rfl⟩
  have hα1 : (α:ℝ) ≤ 1 := α.2.2
  have hpe : 1 ≤ pe := by norm_num [pe]
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = η ^ pe := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; positivity
  -- the number of pieces
  obtain ⟨m, hmd⟩ : ∃ m : ℕ, m = ⌈18 / E⌉₊ + 1 := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by omega
  have hm1r : (1:ℝ) ≤ m := by exact_mod_cast hm1
  have hm0 : (0:ℝ) < m := by linarith
  have hmE : 18 / E ≤ m := by
    rw [hmd]; push_cast; linarith [Nat.le_ceil (18 / E)]
  have hinv : 1 / (m:ℝ) ≤ E / 18 := by
    rw [div_le_iff₀ hm0]; rw [div_le_iff₀ hE0] at hmE; linarith
  have hm1' : 1 / (m:ℝ) ≤ 1 := by rw [div_le_one hm0]; exact hm1r
  have hX9 : (m:ℝ) * (9 * m / (m:ℝ) ^ 5) ≤ E / 2 := by
    have e : (m:ℝ) * (9 * m / (m:ℝ) ^ 5) = 9 * (1 / m) * (1 / m) ^ 2 := by field_simp
    have h2 : (1 / (m:ℝ)) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hm1'
    rw [e]
    calc 9 * (1 / (m:ℝ)) * (1 / m) ^ 2 ≤ 9 * (E / 18) * 1 := by gcongr
      _ = E / 2 := by ring
  have hY1 : (m:ℝ) * (1 / (m:ℝ) ^ 5) ≤ E / 2 := by
    have e : (m:ℝ) * (1 / (m:ℝ) ^ 5) = (1 / m) * (1 / m) ^ 3 := by field_simp
    have h2 : (1 / (m:ℝ)) ^ 3 ≤ 1 := pow_le_one₀ (by positivity) hm1'
    rw [e]
    calc (1 / (m:ℝ)) * (1 / m) ^ 3 ≤ (E / 18) * 1 := by gcongr
      _ ≤ E / 2 := by linarith
  -- the inputs
  obtain ⟨lX, eX, hlX, heX, hpX⟩ := pieces_small.{0} m pe hpe (B := 9 * m / (m:ℝ) ^ 5)
    (by positivity) (ε := E / 4) (by positivity)
  obtain ⟨lY, eY, hlY, heY, hpY⟩ := pieces_small.{0} m pe hpe (B := 1 / (m:ℝ) ^ 5)
    (by positivity) (ε := E / 4) (by positivity)
  obtain ⟨tX, htX⟩ := x_prob hcρ hα hedge hlX (δ := eX / (8 * m + 1)) (by positivity)
  obtain ⟨tY, htY⟩ := y_prob hcρ hα hedge hlY heY
  obtain ⟨tB, htB⟩ := pieces_bad hcρ hα hm1 (E := E / 4) (by positivity)
  refine ⟨m * max (max 1 (1 / (α:ℝ))) (max (max tX tY) tB), fun r hr T hT => ?_⟩
  -- the piece length t = r / m
  obtain ⟨t, htd⟩ : ∃ t : Time, t = r / (m : ℝ≥0) := ⟨_, rfl⟩
  have htc : (t:ℝ) = r / m := by rw [htd]; push_cast; rfl
  have hmt : cut t m = r := by
    apply NNReal.coe_injective
    rw [cut_coe, htc]; field_simp
  have ht0 : max (max 1 (1 / (α:ℝ))) (max (max tX tY) tB) ≤ t := by
    rw [htc, le_div_iff₀ hm0]; linarith
  subst hmt
  have ht1 : (1:ℝ) ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht0
  have htXl : tX ≤ t := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_max_right _ _)) ht0
  have htYl : tY ≤ t := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_max_right _ _)) ht0
  have htBl : tB ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht0
  have hrc : ((cut t m : Time) : ℝ) = m * t := cut_coe t m
  have hmt1 : (1:ℝ) ≤ m * t := one_le_mul_of_one_le_of_one_le hm1r ht1
  have htm : (t:ℝ) ≤ m * t := le_mul_of_one_le_left (NNReal.coe_nonneg _) hm1r
  have htT : (t:ℝ) ≤ T := by rw [hrc] at hT; linarith
  -- the scale
  obtain ⟨M, hMd⟩ : ∃ M, M = Mr ρ frames flags V T (cut t m) := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [hMd, hV]; exact Mr_ge_one (by rw [hrc]; exact hmt1)
  have hM : 0 < M := by linarith
  have hMt : Mr ρ frames flags V T t ≤ M := by
    rw [hMd]; unfold Mr; rw [hrc]
    have : (t:ℝ) ^ ae ≤ ((m:ℝ) * t) ^ ae :=
      Real.rpow_le_rpow (by positivity) htm (by norm_num [ae])
    have hK : 0 ≤ Kh ρ frames flags V T := le_trans zero_le_one (le_max_left _ _)
    exact mul_le_mul_of_nonneg_left this hK
  have hMp : (η * M) ^ pe = E * M ^ pe := by rw [mul_pow, hE]
  have hMp1 : 1 ≤ M ^ pe := one_le_pow₀ hM1
  rw [← hV] at htX htY ⊢
  rw [← hMd]
  constructor
  · -- X
    have hαtt : (α:ℝ) * t ≤ t := mul_le_of_le_one_left (NNReal.coe_nonneg _) hα1
    obtain ⟨n, hnd⟩ : ∃ n : ℕ, n = ⌈((cut t m : Time) : ℝ) + m * ((α:ℝ) * t + t)⌉₊ :=
      ⟨_, rfl⟩
    have hD0 : 0 ≤ (α:ℝ) * t + t := by positivity
    have hn : (⌊((cut t m : Time) : ℝ)⌋₊ : ℝ) + m * ((α:ℝ) * t + t) ≤ n := by
      rw [hnd]
      have := Nat.floor_le (show 0 ≤ ((cut t m : Time) : ℝ) by positivity)
      have := Nat.le_ceil (((cut t m : Time) : ℝ) + m * ((α:ℝ) * t + t))
      linarith
    have hn4 : (n:ℝ) ≤ 4 * m * t := by
      have h := Nat.ceil_lt_add_one
        (show 0 ≤ ((cut t m : Time) : ℝ) + m * ((α:ℝ) * t + t) by positivity)
      rw [← hnd, hrc] at h
      have : (m:ℝ) * ((α:ℝ) * t) ≤ m * t := mul_le_mul_of_nonneg_left hαtt hm0.le
      linarith
    have hsplit := Xr_pieces_le hcρ hα ht1 htT hm1 hD0 hn hn4
    have hbad := htB t htBl n hn4
    rw [← hV] at hsplit hbad
    rw [← hMd] at hsplit
    have hWs := fun i => Wp_size hcρ hα ht1 htT hm1 hn4 i
    simp only [← hV, ← hMd] at hWs
    have htail : ∀ i < m, ρ.real {f | lX ≤ Wp t V n i f / M} ≤ eX := fun i _ => by
      have h := Wp_tail hcρ ht1 hn4 hM hlX (by rw [← hV]; exact hMt)
        (by rw [← hV]; exact htX t htXl T htT) i
      rw [← hV] at h; exact h
    have hpieces := hpX ρ (fun i f => Wp t V n i f / M)
      (fun i _ f => div_nonneg (Wp_nonneg t V n i f) hM.le)
      (fun i _ => (Wp_meas t V n i).div_const M) (fun i _ => (hWs i).1)
      (fun i _ => (hWs i).2) htail (fun j _ k _ => Wp_fac hcρ t V n M pe j k)
    refine pnorm_le_of (fun f => Xr_nonneg V _ f) (by positivity) ?_
    rw [hMp]
    have h1 : M ^ pe * ∫ f, (∑ i ∈ range m, Wp t V n i f / M) ^ pe ∂ρ ≤
        M ^ pe * (E / 2 + E / 4) :=
      mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hM.le _)
    have h2 : E / 4 ≤ E / 4 * M ^ pe := le_mul_of_one_le_right (by positivity) hMp1
    have e : M ^ pe * (E / 2 + E / 4) + E / 4 * M ^ pe = E * M ^ pe := by ring
    linarith
  · -- Y
    have htail : ∀ j < m, ρ.real {f | lY ≤ Vw t V true m j f / M} ≤ eY := by
      intro j hj
      have e1 : {f | lY ≤ Vw t V true m j f / M} = {f | lY * M ≤ Vw t V true m j f} := by
        ext f; simp only [Set.mem_ofPred_eq, le_div_iff₀ hM]
      rw [e1]
      refine (Vw_tail hcρ t V true hj (lY * M)).trans ?_
      refine le_trans (measureReal_mono (s₂ := {f | lY * Mr ρ frames flags V T t ≤
        Yr frames flags V t f}) (fun f hf => show lY * Mr ρ frames flags V T t ≤
        Yr frames flags V t f from le_trans (mul_le_mul_of_nonneg_left hMt hlY.le) hf)
        (measure_ne_top _ _)) ?_
      exact htY t htYl T htT
    have hVi : ∀ j < m, Integrable (fun f => Vw t V true m j f ^ pe) ρ := fun j hj => by
      have h := Vw_int hcρ hα t true hj; rw [← hV] at h; exact h
    have hpieces := hpY ρ (fun j f => Vw t V true m j f / M)
      (fun j _ f => div_nonneg (Vw_nonneg t V true m j f) hM.le)
      (fun j _ => (Vw_meas t V true m j).div_const M)
      (fun j hj => ((hVi j hj).div_const (M ^ pe)).congr
        (ae_of_all _ fun f => by simp only; rw [div_pow]))
      (fun j hj => by
        have h := Vw_size hcρ hα ht1 htT true hm1 hj
        rw [← hV, ← hMd] at h; exact h)
      htail
      (fun j hj k hk => by
        have h := Vw_fac hcρ hα t true hj hM.le hk
        rw [← hV] at h; exact h)
    have hle := Yr_winners_le hcρ hα t hm1 hM
    rw [← hV] at hle
    refine pnorm_le_of (fun f => Yr_nonneg V _ f) (by positivity) ?_
    rw [hMp]
    have h1 : M ^ pe * ∫ f, (∑ j ∈ range m, Vw t V true m j f / M) ^ pe ∂ρ ≤
        M ^ pe * (E / 2 + E / 4) :=
      mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hM.le _)
    have hEM : 0 ≤ E * M ^ pe := mul_nonneg hE0.le (pow_nonneg hM.le _)
    calc ∫ f, Yr frames flags V (cut t m) f ^ pe ∂ρ
        ≤ M ^ pe * ∫ f, (∑ j ∈ range m, Vw t V true m j f / M) ^ pe ∂ρ := hle
      _ ≤ M ^ pe * (E / 2 + E / 4) := h1
      _ = 3 / 4 * (E * M ^ pe) := by ring
      _ ≤ E * M ^ pe := by linarith

/-- Module 12. K(T) stays bounded under the edge hypothesis. -/
theorem K_bounded (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ))
    (hedge : ∀ u, velocity ρ frames (marks ∘ flags) u =
      velocity ρ frames (marks ∘ flags) 0 + α * |u|) :
    ∃ K : ℝ, ∀ T : ℝ, Kh ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T ≤ K := by
  obtain ⟨V, hV⟩ : ∃ V, V = velocity ρ frames (marks ∘ flags) 0 := ⟨_, rfl⟩
  obtain ⟨r₀, hr₀⟩ := size_small hcρ hα hedge (η := 1 / 2) (by norm_num)
  obtain ⟨K₀, hK₀⟩ := size_bdd hcρ hα (max r₀ 1)
  rw [← hV] at hr₀ hK₀ ⊢
  refine ⟨max 1 K₀, fun T => ?_⟩
  have hKT1 : 1 ≤ Kh ρ frames flags V T := le_max_left _ _
  have hsup : sSup (sizeAt ρ frames flags V '' Set.Icc 1 T) ≤
      max K₀ (Kh ρ frames flags V T / 2) := by
    refine Real.sSup_le ?_ (le_trans (by linarith) (le_max_right _ _))
    rintro _ ⟨l, ⟨hl1, hlT⟩, rfl⟩
    by_cases hl : l ≤ max r₀ 1
    · exact le_trans (hK₀ ⟨l, ⟨hl1, hl⟩, rfl⟩) (le_max_left _ _)
    · rw [not_le] at hl
      refine le_trans ?_ (le_max_right _ _)
      have hl0 : 0 < l := by linarith
      have hlc : ((l.toNNReal : Time) : ℝ) = l := Real.coe_toNNReal _ hl0.le
      have h := hr₀ l.toNNReal (by rw [hlc]; linarith [le_max_left r₀ 1]) T
        (by rw [hlc]; exact hlT)
      rw [hlc] at h
      unfold sizeAt
      have hM : Mr ρ frames flags V T l = Kh ρ frames flags V T * l ^ ae := rfl
      have hla : l ^ (-ae) * l ^ ae = 1 := by rw [← Real.rpow_add hl0]; simp
      have hmx : max (pnorm ρ (Xr frames flags V l.toNNReal))
          (pnorm ρ (Yr frames flags V l.toNNReal)) ≤ 1 / 2 * Mr ρ frames flags V T l :=
        max_le h.1 h.2
      calc l ^ (-ae) * max (pnorm ρ (Xr frames flags V l.toNNReal))
            (pnorm ρ (Yr frames flags V l.toNNReal))
          ≤ l ^ (-ae) * (1 / 2 * Mr ρ frames flags V T l) :=
            mul_le_mul_of_nonneg_left hmx (Real.rpow_nonneg hl0.le _)
        _ = Kh ρ frames flags V T / 2 * (l ^ (-ae) * l ^ ae) := by rw [hM]; ring
        _ = Kh ρ frames flags V T / 2 := by rw [hla, mul_one]
  have hKh : Kh ρ frames flags V T ≤ max (max 1 K₀) (Kh ρ frames flags V T / 2) := by
    rw [max_assoc]; exact max_le_max le_rfl hsup
  rcases le_max_iff.mp hKh with h | h
  · exact h
  · linarith

end Film

end TetrominoDeposition.Cell.Edge
