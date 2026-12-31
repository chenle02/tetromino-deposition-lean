/-
Le Chen. The edge, module 9: the last sentence of L:power-edge-pair.
The mean deficit is o(M_r), with a first age chosen before the fraction.
-/
module

public import TetrominoDeposition.Mix.Edge.Pair
public import TetrominoDeposition.Cell.Edge.Mean

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace TetrominoDeposition.Mix.Edge

open Graphical Cell Chord Cell.Edge

variable {α : unitInterval} {P : Measure Film}

/-- The set where the join fails, from the exceptional set of `edge_pair`. -/
lemma join_compl [IsProbabilityMeasure P] (hc : MarkedClocks α P frames flags) {v C M' η : ℝ}
    {r' : Time} {k : ℤ}
    (h : ∃ Bad : Set Film, P Bad ≤ ENNReal.ofReal η ∧ ∀ f, readyFilm f → f ∉ Bad → ∃ q : ℤ,
      passage (frames f) (marks (flags f)) 0 r' k 0 = ↑q ∧ (r':ℝ) * v - C * M' ≤ q) :
    P (joinSet v C M' r' k)ᶜ ≤ ENNReal.ofReal η := by
  obtain ⟨Bad, hB, hq⟩ := h
  have hsub : (joinSet v C M' r' k)ᶜ ⊆ {f | ¬ readyFilm f} ∪ Bad := by
    intro f hf
    by_contra hn
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_not] at hn
    obtain ⟨q, hp, hv⟩ := hq f hn.1 hn.2
    refine hf ⟨q, (probe_early_iff hn.1 r' k 0 q).mpr ?_, hv⟩
    rw [flags_marks f, hp]
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [ae_iff.mp (film_ready hc), zero_add]
  exact hB

variable [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- The pointwise bound on a ready film. -/
lemma mean_point {C M' M c : ℝ} {s r' r : Time} (hsr : s + r' = r) {n : ℕ} {a : ℤ}
    (hsub : Finset.Icc a (a + n) ⊆ sites (age α s)) (hC : 0 ≤ C * M') (hM : 0 < M) (hc : 1 ≤ c)
    {f : Film} (hf : readyFilm f) :
    (r:ℝ) * (v0 P) - flat frames flags r 0 f ≤
      -Jmax s (s * (v0 P)) n a (early s f) + C * M' +
        2 * c * M * (badFilms P (v0 P) C M' s r' n a).indicator 1 f +
        M / c ^ 79 * ((Xs P α s f / M) ^ pe + (Ys P r f / M) ^ pe) := by
  set Z := Jmax s (s * (v0 P)) n a (early s f)
  have hX0 := Xs_nonneg P α s f
  have hY0 := Ys_nonneg P r f
  have hδY : (r:ℝ) * (v0 P) - flat frames flags r 0 f ≤ Ys P r f := le_max_left _ _
  have hZX : Z ≤ Xs P α s f := by
    simp only [Z]
    rw [Jmax_early hf (tape_eq f)]
    refine Finset.sup'_le _ _ fun y hy => ?_
    exact le_Xs (hsub hy) f
  refine point_alg hX0 hY0 hC hM hc hδY hZX ?_
  by_cases hb : f ∈ badFilms P (v0 P) C M' s r' n a
  · right; simp [Set.indicator_of_mem hb]
  · left
    refine ⟨by simp [Set.indicator_of_notMem hb], ?_⟩
    have hb2 : separate s f ∉ failPairs (v0 P) C M' s r' n a := fun h => hb (Or.inr h)
    simp only [failPairs, separate, Set.mem_ofPred_eq, Set.mem_compl_iff, not_not] at hb2
    obtain ⟨q, hq, hqv⟩ := hb2
    have hj := flat_join hf hq
    rw [hsr, pathTop_early hf, pathTop_early hf] at hj
    have hflat : flat frames flags r 0 f =
        lineScore (frames f) f.val.2 0 (initialWindow r) .output 0 := by
      rw [flags_marks f]; rfl
    have hZ : Z = lineScore (frames f) f.val.2 (amax s a n (early s f)) (initialWindow s) .output 0
        - s * (v0 P) := by rw [← pathTop_early hf]; exact Jmax_amax _ _ _ _ _
    have hr : (r:ℝ) = s + r' := by rw [← hsr, NNReal.coe_add]
    rw [hflat]
    rw [hr]
    linarith

/-- The mean at fixed parameters: the join at r' from every site of the box, and the box mean
at s. -/
lemma mean_fixed {ε K T : ℝ} (E : Triple α P ε K T)
    {s r' r : Time} (hsr : s + r' = r) (hs1 : 1 ≤ (α:ℝ) * s) (hrT : (α:ℝ) * r ≤ T)
    {n : ℕ} {a : ℤ} (hsub : Finset.Icc a (a + n) ⊆ sites (age α s)) {C η c ξ : ℝ} (hC : 0 ≤ C)
    (hη : 0 ≤ η) (hc : 1 ≤ c) (hξ : 0 ≤ ξ)
    (hpair : ∀ k ∈ Finset.Icc a (a + n),
      P (joinSet (v0 P) C (Mu α K r') r' k)ᶜ ≤ ENNReal.ofReal η)
    (hbox : -(ξ * Mu α K s) ≤
      ∫ f, (Finset.Icc a (a + n)).sup' (icc_ne a _)
        (fun y => flat frames flags s y f - s * v0 P) ∂P) :
    (r:ℝ) * v0 P - ∫ f, flat frames flags r 0 f ∂P ≤
      ξ * Mu α K r +
      C * Mu α K r' +
      2 * c * Mu α K r * η +
      2 * Mu α K r / c ^ 79 := by
  have hcP := E.clocks
  have hα := E.pos
  set M := Mu α K r
  set M' := Mu α K r'
  set Ms := Mu α K s
  have hsr' : (r:ℝ) = s + r' := by rw [← hsr, NNReal.coe_add]
  have hsr_le : (s:ℝ) ≤ r := by rw [hsr']; linarith [r'.coe_nonneg]
  have hasr : (α:ℝ) * s ≤ α * r := mul_le_mul_of_nonneg_left hsr_le hα.le
  have hr1 : 1 ≤ (α:ℝ) * r := hs1.trans hasr
  have hnn : ∀ t : Time, 0 ≤ Mu α K t := fun t => div_nonneg (mul_nonneg
    (by linarith [E.one_le]) (Real.rpow_nonneg (by positivity) _)) (Real.sqrt_nonneg _)
  have hM : 0 < M := E.scale_pos (by linarith)
  have hM' : 0 ≤ M' := hnn r'
  have hMs0 : 0 ≤ Ms := hnn s
  have hMs : Ms ≤ M := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) hasr (by norm_num [Cell.Edge.ae]))
    (by linarith [E.one_le])) (Real.sqrt_nonneg _)
  -- the moments
  have hXm : ∫ f, |Xs P α s f| ^ pe ∂P ≤ M ^ pe :=
    (E.sizes s hs1 (hasr.trans hrT)).1.trans (pow_le_pow_left₀ hMs0 hMs pe)
  have hYm : ∫ f, |Ys P r f| ^ pe ∂P ≤ M ^ pe := (E.sizes r hr1 hrT).2
  -- the bad films
  have hBad : P.real (badFilms P (v0 P) C M' s r' n a) ≤ η := by
    have h := badFilms_mass (s := s) hcP hpair
    rw [measureReal_def]
    exact (ENNReal.toReal_le_of_le_ofReal hη h)
  -- the box quantity
  have hZae : (fun f => (Finset.Icc a (a + n)).sup' (icc_ne a _)
      (fun y => flat frames flags s y f - s * (v0 P))) =ᵐ[P]
      fun f => Jmax s (s * (v0 P)) n a (early s f) := by
    filter_upwards [film_ready hcP] with f hf
    exact (Jmax_early hf (tape_eq f) s (s * (v0 P)) n a).symm
  have hZ : Integrable (fun f => Jmax s (s * (v0 P)) n a (early s f)) P :=
    (imax_int hcP hα s a n).congr hZae
  have hZI : -(ξ * Ms) ≤ ∫ f, Jmax s (s * (v0 P)) n a (early s f) ∂P := by
    rw [← integral_congr_ae hZae]; exact hbox
  -- the shortfall
  have hflat : Integrable (flat frames flags r 0) P := by
    have h := (flat_int hcP hα r 0).add (integrable_const ((r:ℝ) * (v0 P)))
    refine h.congr (ae_of_all _ fun f => ?_)
    exact sub_add_cancel _ _
  have hδ : Integrable (fun f => (r:ℝ) * (v0 P) - flat frames flags r 0 f) P :=
    (integrable_const _).sub hflat
  have hδI : ∫ f, ((r:ℝ) * (v0 P) - flat frames flags r 0 f) ∂P =
      (r:ℝ) * (v0 P) - ∫ f, flat frames flags r 0 f ∂P := by
    rw [integral_sub (integrable_const _) hflat, integral_const, probReal_univ, one_smul]
  have hpt : ∀ᵐ f ∂P, (r:ℝ) * (v0 P) - flat frames flags r 0 f ≤
      -Jmax s (s * (v0 P)) n a (early s f) + C * M' +
        2 * c * M * (badFilms P (v0 P) C M' s r' n a).indicator 1 f +
        M / c ^ 79 * ((Xs P α s f / M) ^ pe + (Ys P r f / M) ^ pe) := by
    filter_upwards [film_ready hcP] with f hf
    exact mean_point hsr hsub (mul_nonneg hC hM') hM hc hf
  have hfin := integral_split (badFilms_meas (v0 P) C M' s r' n a) hM hc hδ hZ
    (E.Xs_pow s) (E.Ys_pow r) (fun f => Xs_nonneg P α s f)
    (fun f => Ys_nonneg P r f) hpt hXm hYm hBad
  rw [hδI] at hfin
  have h1 : ξ * Ms ≤ ξ * M := mul_le_mul_of_nonneg_left hMs hξ
  have e : 2 * c * M * η = 2 * c * M * η := rfl
  linarith

/-- **The mean deficit, uniformly**: for each θ a first age that serves every fraction, every
defect κ with κ T ≤ 1 and every bound of the sizes. -/
theorem edge_mean {θ : ℝ} (hθ : 0 < θ) : ∃ r₀ : ℝ, 1 ≤ r₀ ∧
    ∀ (α : unitInterval) (P : Measure Film) [IsProbabilityMeasure P] (ε K T : ℝ),
      Triple α P ε K T → ∀ r : Time, r₀ ≤ (α:ℝ) * r → (α:ℝ) * r ≤ T →
      (r:ℝ) * v0 P - ∫ f, flat frames flags r 0 f ∂P ≤ θ * Mu α K r := by
  -- the split level c and the failure probability η
  set c : ℝ := max 1 (8 / θ) with hcdef
  have hc1 : 1 ≤ c := le_max_left _ _
  have hc0 : 0 < c := by linarith
  have hc8 : 8 ≤ θ * c := by
    have := le_max_right 1 (8 / θ); rw [div_le_iff₀ hθ] at this; linarith
  set η : ℝ := θ / (8 * c) with hηdef
  have hη : 0 < η := by positivity
  obtain ⟨C, r₁, hC, hr₁, hpair⟩ := edge_pair hη
  -- the reserved fraction κ and the box
  set κ : ℝ := min (1 / 2) ((θ / (4 * C)) ^ 16) with hκdef
  have hκ0 : 0 < κ := lt_min (by norm_num) (by positivity)
  have hκ2 : κ ≤ 1 / 2 := min_le_left _ _
  have hκa : C * κ ^ Cell.Edge.ae ≤ θ / 4 := by
    have h1 : κ ^ Cell.Edge.ae ≤ ((θ / (4 * C)) ^ 16) ^ Cell.Edge.ae :=
      Real.rpow_le_rpow hκ0.le (min_le_right _ _) (by norm_num [Cell.Edge.ae])
    have h2 : ((θ / (4 * C)) ^ 16) ^ Cell.Edge.ae = θ / (4 * C) := by
      have e : Cell.Edge.ae = ((16 : ℕ) : ℝ)⁻¹ := by norm_num [Cell.Edge.ae]
      rw [e]; exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
    rw [h2] at h1
    calc C * κ ^ Cell.Edge.ae ≤ C * (θ / (4 * C)) := mul_le_mul_of_nonneg_left h1 hC.le
      _ = θ / 4 := by field_simp
  set ϱ : ℝ := κ / 240 with hϱdef
  have hϱ0 : 0 < ϱ := by positivity
  have hϱ : ϱ < 1 / 16 := by rw [hϱdef]; linarith
  set ξ : ℝ := min (θ / 4) (1 / 2) with hξdef
  have hξ0 : 0 < ξ := lt_min (by positivity) (by norm_num)
  have hξ1 : ξ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨t₀, ht₀, hbox⟩ := box_mean hϱ0 hϱ hξ0 hξ1
  refine ⟨max (2 * t₀) (r₁ / κ), (by linarith : (1:ℝ) ≤ 2 * t₀).trans (le_max_left _ _),
    fun α P _ ε K T E r hr hrT => ?_⟩
  have hα := E.pos
  have hrt : 2 * t₀ ≤ (α:ℝ) * r := (le_max_left _ _).trans hr
  have hrr : r₁ / κ ≤ (α:ℝ) * r := (le_max_right _ _).trans hr
  have hr0 : 0 ≤ (r:ℝ) := r.coe_nonneg
  have har0 : 0 ≤ (α:ℝ) * r := by positivity
  -- the two durations
  set r' : Time := ⟨κ * r, by positivity⟩
  set s : Time := ⟨(1 - κ) * r, mul_nonneg (by linarith) hr0⟩
  have hr'c : (r':ℝ) = κ * r := rfl
  have hsc : (s:ℝ) = (1 - κ) * r := rfl
  have hsr : s + r' = r := NNReal.eq (by rw [NNReal.coe_add, hsc, hr'c]; ring)
  have hs_half : (α:ℝ) * r / 2 ≤ α * s := by rw [hsc]; nlinarith
  have hs1 : 1 ≤ (α:ℝ) * s := by linarith
  have hsr_le : (α:ℝ) * s ≤ α * r := by rw [hsc]; nlinarith
  have hr'1 : r₁ ≤ (α:ℝ) * r' := by
    rw [div_le_iff₀ hκ0] at hrr; rw [hr'c]; linarith
  have hr'r : (α:ℝ) * r' ≤ α * r := by rw [hr'c]; nlinarith
  -- the box of sites left of 0
  set n : ℕ := ⌊ϱ * α * s⌋₊ with hndef
  set a : ℤ := -(n : ℤ) with hadef
  have han : a + n = 0 := by rw [hadef]; ring
  have hn : (n : ℝ) ≤ ϱ * α * s := Nat.floor_le (by positivity)
  have hnr : (n : ℝ) ≤ α * (r':ℝ) / 120 := by
    have h1 : ϱ * (α * s) ≤ ϱ * (α * r) := mul_le_mul_of_nonneg_left hsr_le hϱ0.le
    have h2 : ϱ * (α * r) ≤ α * (r':ℝ) / 120 := by
      rw [hr'c, hϱdef]
      have : 0 ≤ κ * ((α:ℝ) * r) := by positivity
      linarith
    linarith
  have hsub : Finset.Icc a (a + n) ⊆ sites (age α s) := by
    intro y hy
    have hns : n ≤ ⌊((age α s : Time) : ℝ)⌋₊ := by
      refine Nat.floor_le_floor ?_
      rw [age_coe]
      have := mul_le_mul_of_nonneg_right (by linarith : ϱ ≤ 1) (by linarith : (0:ℝ) ≤ α * s)
      linarith
    rw [Finset.mem_Icc, han] at hy
    simp only [sites, Finset.mem_Icc]
    omega
  have hpair' : ∀ k ∈ Finset.Icc a (a + n),
      P (joinSet (v0 P) C (Mu α K r') r' k)ᶜ ≤ ENNReal.ofReal η := by
    intro k hk
    rw [Finset.mem_Icc, han] at hk
    refine join_compl E.clocks (hpair α P ε K T E r' hr'1 (hr'r.trans hrT) k ?_)
    have hk1 : -(n:ℝ) ≤ k := by
      have : -(n:ℤ) ≤ k := by rw [← hadef]; exact hk.1
      exact_mod_cast this
    have hk2 : (k:ℝ) ≤ 0 := by exact_mod_cast hk.2
    rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n]
  have hbox' := (hbox α P ε K T E s (by linarith) (hsr_le.trans hrT) a).2
  have hfix := mean_fixed E hsr hs1 hrT hsub hC.le hη.le hc1 hξ0.le hpair' hbox'
  -- collect the four terms
  set M := Mu α K r
  have hM : 0 < M := E.scale_pos (by linarith)
  have hM' : Mu α K r' = κ ^ Cell.Edge.ae * M := by
    simp only [Mu, M, hr'c]
    rw [show (α:ℝ) * (κ * r) = κ * (α * r) by ring, Real.mul_rpow hκ0.le har0]; ring
  rw [hM'] at hfix
  have t1 : ξ * M ≤ θ / 4 * M := mul_le_mul_of_nonneg_right (min_le_left _ _) hM.le
  have t2 : C * (κ ^ Cell.Edge.ae * M) ≤ θ / 4 * M := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hκa hM.le
  have t3 : 2 * c * M * η = θ / 4 * M := by rw [hηdef]; field_simp; ring
  have t4 : 2 * M / c ^ 79 ≤ θ / 4 * M := by
    have h79 : c ≤ c ^ 79 := le_self_pow₀ hc1 (by norm_num)
    have h1 : 2 / c ^ 79 ≤ 2 / c := div_le_div_of_nonneg_left (by norm_num) hc0 h79
    have h2 : 2 / c ≤ θ / 4 := by rw [div_le_iff₀ hc0]; linarith
    calc 2 * M / c ^ 79 = 2 / c ^ 79 * M := by ring
      _ ≤ θ / 4 * M := mul_le_mul_of_nonneg_right (h1.trans h2) hM.le
  linarith

end TetrominoDeposition.Mix.Edge
