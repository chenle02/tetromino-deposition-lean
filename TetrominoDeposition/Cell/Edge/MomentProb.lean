/-
Le Chen. The edge chord, module 12 (moments), part 5: helpers for the probabilities (Book,
Chapter 14). Everything is stated with explicit quantitative hypotheses; the in-probability
statements themselves come later.

(1) The centre-0 bound (`first0_le`): if every join from |k| ≤ n over the window [s, s + r']
fails with probability at most 1/4 and costs at most a/2, then
ρ{max over |x| ≤ n of (f_s(x) − s v)₊ ≥ a} ≤ (4/3) ρ{f_{s+r'}(0) − (s + r') v ≥ a/2}
(best site `amax`, the join `flat_join`, fresh clocks `film_restrict`).
(2) The cover step (`cover_le`): a box of radius N is covered by nbox N n translates of the box
of radius n, each with the same law (`boxMax_cover`, `boxMax_shift_set`).
(3) The last interval (`last_tail`, `last_tail'`, `nbox_le'`): Markov with the 80th moment of the
box maximum on the late film; with a = b M_r / 2 the bound is nbox · (2/b)^80 (r'/r)^5.
(4) The two-interval bound (`Xr_le_two`): outside the reach event of the last window,
X_{s+r'} ≤ A + X_last, A the box maximum at time s.
(5) The size of the winners (`Vw_mean`, `Vw_size`): E V_j^80 = E Y_t^80, hence
E(V_j / M_r)^80 ≤ m^{−5} for r = m t (the W counterpart is `Wp_size`).
-/
module

public import TetrominoDeposition.Cell.Edge.MomentWinners

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace TetrominoDeposition.Cell.Edge

open Graphical Chord

section Film

variable {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]

/-! ### (1) The centre-0 bound -/

lemma boxMax_early (s : Time) (v : ℝ) (n : ℕ) (f : Film) :
    boxMax s v n 0 f = Wfun s v n (early s f) := by
  rw [boxMax_eq]; rfl

lemma amax_abs (s : Time) (n : ℕ) (e : Film) : |((amax s (-(n:ℤ)) (2 * n) e : ℤ) : ℝ)| ≤ n := by
  have hmem := amax_mem s (-(n:ℤ)) (2 * n) e
  have h : -(n:ℤ) + ((2 * n : ℕ) : ℤ) = n := by push_cast; ring
  rw [h] at hmem
  exact abs_le_of_mem_box hmem

lemma Wfun_le_amax (s : Time) (v : ℝ) (n : ℕ) (e : Film) :
    Wfun s v n e ≤ max (pathTop s e (amax s (-(n:ℤ)) (2 * n) e) - s * v) 0 := by
  unfold Wfun boxF
  refine Finset.sup'_le _ _ fun y hy => ?_
  have h : -(n:ℤ) + ((2 * n : ℕ) : ℤ) = n := by push_cast; ring
  have hy' : y ∈ Icc (-(n:ℤ)) (-(n:ℤ) + ((2 * n : ℕ) : ℤ)) := by rw [h]; exact hy
  exact max_le_max (sub_le_sub_right (le_amax s (-(n:ℤ)) (2 * n) e y hy') _) le_rfl

/-- (1) The centre-0 bound. -/
theorem first0_le (hcρ : MarkedClocks α ρ frames flags) {v0 C M' a : ℝ} {s r' : Time} {n : ℕ}
    (hk : ∀ k : ℤ, |(k:ℝ)| ≤ n → ρ (joinSet v0 C M' r' k)ᶜ ≤ ENNReal.ofReal (1 / 4))
    (ha : 0 < a) (hCM : C * M' ≤ a / 2) :
    ρ.real {f | a ≤ boxMax s v0 n 0 f} ≤
      4 / 3 * ρ.real {f | a / 2 ≤ flat frames flags (s + r') 0 f - ((s + r' : Time) : ℝ) * v0} := by
  obtain ⟨E, hEd⟩ : ∃ E : Set Film, E = {e | a ≤ Wfun s v0 n e} := ⟨_, rfl⟩
  have hE : MeasurableSet E := by
    rw [hEd]; exact measurableSet_le measurable_const (Wfun_meas s v0 n)
  have hX : {f | a ≤ boxMax s v0 n 0 f} = early s ⁻¹' E := by
    ext f; rw [hEd]; simp only [Set.mem_ofPred_eq, Set.mem_preimage, boxMax_early]
  have hS := failPairs_meas v0 C M' s r' (2 * n) (-(n:ℤ))
  have hsl : ∀ G ∈ E, ρ (Prod.mk G ⁻¹' failPairs v0 C M' s r' (2 * n) (-(n:ℤ))) ≤
      ENNReal.ofReal (1 / 4) := fun G _ => by
    have he : Prod.mk G ⁻¹' failPairs v0 C M' s r' (2 * n) (-(n:ℤ)) =
        (joinSet v0 C M' r' (amax s (-(n:ℤ)) (2 * n) G))ᶜ := by
      ext H; simp only [failPairs, Set.mem_preimage, Set.mem_ofPred_eq]
    rw [he]
    exact hk _ (amax_abs s n G)
  have hF := film_restrict hcρ s hE hS hsl
  rw [← hX] at hF
  obtain ⟨Good, hGd⟩ : ∃ Good : Set Film, Good =
      {f | a / 2 ≤ flat frames flags (s + r') 0 f - ((s + r' : Time) : ℝ) * v0} := ⟨_, rfl⟩
  have hsub : {f | a ≤ boxMax s v0 n 0 f} ≤ᵐ[ρ]
      (Good ∪ separate s ⁻¹' (Prod.fst ⁻¹' E ∩ failPairs v0 C M' s r' (2 * n) (-(n:ℤ))) : Set Film) := by
    filter_upwards [film_ready hcρ] with f hf hfX
    have hfX' : a ≤ boxMax s v0 n 0 f := hfX
    have hEf : early s f ∈ E := by rw [hEd]; show a ≤ Wfun s v0 n (early s f); rwa [← boxMax_early]
    by_cases hfail : separate s f ∈ Prod.fst ⁻¹' E ∩ failPairs v0 C M' s r' (2 * n) (-(n:ℤ))
    · exact Or.inr hfail
    left
    have hj : late s f ∈ joinSet v0 C M' r' (amax s (-(n:ℤ)) (2 * n) (early s f)) := by
      by_contra hc
      exact hfail ⟨hEf, hc⟩
    obtain ⟨q, hq, hqv⟩ := hj
    have hjoin := flat_join hf hq
    have hmax := (boxMax_early s v0 n f) ▸ hfX'
    have hle := hmax.trans (Wfun_le_amax s v0 n (early s f))
    have hpos : a ≤ pathTop s (early s f) (amax s (-(n:ℤ)) (2 * n) (early s f)) - s * v0 := by
      rcases le_max_iff.mp hle with h | h
      · exact h
      · linarith
    have e1 : flat frames flags (s + r') 0 f = pathTop (s + r') (early (s + r') f) 0 := by
      rw [← prof_flat hf]; rfl
    rw [hGd]
    show a / 2 ≤ flat frames flags (s + r') 0 f - ((s + r' : Time) : ℝ) * v0
    rw [e1]
    push_cast
    linarith
  have h1 : ρ {f | a ≤ boxMax s v0 n 0 f} ≤
      ρ Good + ENNReal.ofReal (1 / 4) * ρ {f | a ≤ boxMax s v0 n 0 f} :=
    (measure_mono_ae hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl hF))
  have hne : ρ Good + ENNReal.ofReal (1 / 4) * ρ {f | a ≤ boxMax s v0 n 0 f} ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)⟩
  have h2 := ENNReal.toReal_mono hne h1
  rw [ENNReal.toReal_add (measure_ne_top _ _)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at h2
  rw [← hGd]
  simp only [measureReal_def] at h2 ⊢
  linarith

/-! ### (2) The cover step -/

/-- (2) ρ(box maximum of radius N ≥ a) ≤ nbox N n · ρ(box maximum of radius n ≥ a). -/
theorem cover_le (hcρ : MarkedClocks α ρ frames flags) (s : Time) (v : ℝ) (N n : ℕ) (a : ℝ) :
    ρ.real {f | a ≤ boxMax s v N 0 f} ≤ nbox N n * ρ.real {f | a ≤ boxMax s v n 0 f} := by
  have hsub : {f | a ≤ boxMax s v N 0 f} ⊆
      ⋃ j ∈ range (nbox N n), {f | a ≤ boxMax s v n (ctr N n j) f} := by
    intro f hf
    have hf' : a ≤ boxMax s v N 0 f := hf
    obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_sup' (nbox_ne N n)
      (fun j => boxMax s v n (ctr N n j) f)
    have h := hf'.trans (boxMax_cover s v N n f)
    rw [he] at h
    exact Set.mem_iUnion₂.mpr ⟨j, hj, h⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  rw [sum_congr rfl fun j _ => boxMax_shift_set hcρ s v n (ctr N n j) a, sum_const, card_range,
    nsmul_eq_mul]

/-! ### (3) The last interval -/

lemma nbox_le' {L a : ℕ} {R r' : ℝ} (h1 : 1 ≤ r') (ha : r' - 1 < a) (hL : (L:ℝ) ≤ R) :
    (nbox L a : ℝ) ≤ 2 * R / r' + 1 := by
  have hw : (0:ℝ) < 2 * a + 1 := by positivity
  have hd : ((2 * L / (2 * a + 1) : ℕ) : ℝ) ≤ (2 * L : ℝ) / (2 * a + 1) := by
    have := Nat.cast_div_le (α := ℝ) (m := 2 * L) (n := 2 * a + 1)
    push_cast at this; exact this
  have h2 : (2 * L : ℝ) / (2 * a + 1) ≤ 2 * R / r' := by
    rw [div_le_div_iff₀ hw (by linarith)]
    have hL0 : (0:ℝ) ≤ L := Nat.cast_nonneg L
    nlinarith
  simp only [nbox]; push_cast
  linarith

/-- (3) Markov on the late film: ρ{X_last ≥ a} ≤ nbox L ⌊r'⌋ · M_{r'}^80 / a^80. -/
theorem last_tail (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ)) {T : ℝ} (s : Time)
    {r' : Time} (h1 : 1 ≤ (r':ℝ)) (hT : (r':ℝ) ≤ T) (L : ℕ) {a : ℝ} (ha : 0 < a) :
    ρ.real {f | a ≤ boxMax r' (velocity ρ frames (marks ∘ flags) 0) L 0 (late s f)} ≤
      nbox L ⌊(r':ℝ)⌋₊ * Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r' ^ pe /
        a ^ pe := by
  obtain ⟨V, hV⟩ : ∃ V, V = velocity ρ frames (marks ∘ flags) 0 := ⟨_, rfl⟩
  rw [← hV]
  have hSm : MeasurableSet {g | a ≤ boxMax r' V L 0 g} :=
    measurableSet_le measurable_const (boxMax_meas r' V L 0)
  have hpre : ρ.real {f | a ≤ boxMax r' V L 0 (late s f)} = ρ.real {g | a ≤ boxMax r' V L 0 g} := by
    have e : {f | a ≤ boxMax r' V L 0 (late s f)} = late s ⁻¹' {g | a ≤ boxMax r' V L 0 g} := rfl
    rw [e, measureReal_def, measureReal_def,
      (late_mp hcρ s).measure_preimage hSm.nullMeasurableSet]
  rw [hpre]
  have hb := boxMax_moment hcρ r' V L ⌊(r':ℝ)⌋₊ (p := pe) (by rw [hV]; exact boxX_int hcρ hα r')
  have hX : ∫ f, boxMax r' V ⌊(r':ℝ)⌋₊ 0 f ^ pe ∂ρ ≤ Mr ρ frames flags V T r' ^ pe := by
    rw [hV]; exact boxX_moment hcρ hα h1 hT
  have hmk := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun f => pow_nonneg (boxMax_nonneg r' V L 0 f) pe) hb.1 (a ^ pe)
  have hmono : ρ.real {g | a ≤ boxMax r' V L 0 g} ≤
      ρ.real {g | a ^ pe ≤ boxMax r' V L 0 g ^ pe} :=
    measureReal_mono fun g hg => pow_le_pow_left₀ ha.le hg pe
  have hap : 0 < a ^ pe := pow_pos ha pe
  rw [le_div_iff₀ hap]
  have hn0 : (0:ℝ) ≤ nbox L ⌊(r':ℝ)⌋₊ := Nat.cast_nonneg _
  calc ρ.real {g | a ≤ boxMax r' V L 0 g} * a ^ pe
      ≤ a ^ pe * ρ.real {g | a ^ pe ≤ boxMax r' V L 0 g ^ pe} := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hmono hap.le
    _ ≤ ∫ g, boxMax r' V L 0 g ^ pe ∂ρ := hmk
    _ ≤ nbox L ⌊(r':ℝ)⌋₊ * ∫ f, boxMax r' V ⌊(r':ℝ)⌋₊ 0 f ^ pe ∂ρ := hb.2
    _ ≤ nbox L ⌊(r':ℝ)⌋₊ * Mr ρ frames flags V T r' ^ pe := mul_le_mul_of_nonneg_left hX hn0

/-- (3) The last interval at the threshold a = b M_r / 2: nbox · (2/b)^80 (r'/r)^5. -/
theorem last_tail' (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ)) {T r : ℝ} (s : Time)
    {r' : Time} (h1 : 1 ≤ (r':ℝ)) (hT : (r':ℝ) ≤ T) (hr : 0 < r) (L : ℕ) {b : ℝ} (hb : 0 < b) :
    ρ.real {f | b * Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r / 2 ≤
        boxMax r' (velocity ρ frames (marks ∘ flags) 0) L 0 (late s f)} ≤
      nbox L ⌊(r':ℝ)⌋₊ * (2 / b) ^ pe * ((r':ℝ) / r) ^ 5 := by
  have hM := Mr_pos' (ρ := ρ) T hr
  have h := last_tail hcρ hα s h1 hT L (a := b * Mr ρ frames flags
    (velocity ρ frames (marks ∘ flags) 0) T r / 2) (by positivity)
  refine h.trans (le_of_eq ?_)
  have e1 := Mr_pow (ρ := ρ) T (x := (r':ℝ)) (by positivity)
  have e2 := Mr_pow (ρ := ρ) T (x := r) hr.le
  have hK : 0 < Kh ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T := by
    have : (1:ℝ) ≤ Kh ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T := le_max_left _ _
    linarith
  rw [div_pow, mul_pow, e1, e2, div_pow, div_pow]
  field_simp

/-! ### (4) The two-interval bound -/

/-- (4) Outside the reach event of the last window, X_{s+r'} ≤ A + X_last. -/
theorem Xr_le_two {f : Film} (hf : readyFilm f) (v : ℝ) (s r' : Time) {N : ℕ} {D : ℝ}
    (hN : (⌊((s + r' : Time) : ℝ)⌋₊ : ℝ) + D ≤ N)
    (hgood : f ∉ reachBad s r' (Icc (-(⌊((s + r' : Time) : ℝ)⌋₊ : ℤ)) ⌊((s + r' : Time) : ℝ)⌋₊) D) :
    Xr frames flags v (s + r') f ≤
      boxMax s v N 0 f + boxMax r' v ⌊((s + r' : Time) : ℝ)⌋₊ 0 (late s f) := by
  rw [Xr_box hf, boxMax_eq]
  refine Finset.sup'_le _ _ fun y hy => max_le ?_
    (add_nonneg (boxMax_nonneg _ _ _ _ _) (boxMax_nonneg _ _ _ _ _))
  have hy' := abs_le_of_mem_box hy
  obtain ⟨z, hz, hsplit⟩ := flat_split_le hf s r' y
  obtain ⟨h1, h2⟩ := not_reachBad hgood hy
  have hzy := reach_abs hf hz h2.le h1.le
  have hz' : |(z:ℝ)| ≤ N := by
    have := abs_sub_abs_le_abs_sub (z:ℝ) y; linarith
  have hA : prof s z f - s * v ≤ boxMax s v N 0 f := by
    rw [boxMax_eq]; exact le_boxF (g := fun y => prof s y f) hz'
  have hB : pathTop r' (excerpt s r' f) y - r' * v ≤
      boxMax r' v ⌊((s + r' : Time) : ℝ)⌋₊ 0 (late s f) := by
    rw [boxMax_eq]; exact le_boxF (g := fun y => prof r' y (late s f)) hy'
  have e1 : prof (s + r') y f = pathTop (s + r') (early (s + r') f) y := rfl
  have e2 : prof s z f = pathTop s (early s f) z := rfl
  rw [e2] at hA
  show prof (s + r') y f - ((s + r' : Time) : ℝ) * v ≤ _
  rw [e1]
  have key : ((s + r' : Time) : ℝ) * v = s * v + r' * v := by push_cast; ring
  linarith

/-! ### (5) The size of the winners -/

/-- (5) E V_j^80 = E Y_t^80. -/
theorem Vw_mean (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ)) (t : Time) (c : Bool)
    {m j : ℕ} (hj : j < m) :
    ∫ f, Vw t (velocity ρ frames (marks ∘ flags) 0) c m j f ^ pe ∂ρ =
      ∫ f, Yr frames flags (velocity ρ frames (marks ∘ flags) 0) t f ^ pe ∂ρ := by
  obtain ⟨V, hV⟩ : ∃ V, V = velocity ρ frames (marks ∘ flags) 0 := ⟨_, rfl⟩
  rw [← hV]
  have hu : ∀ z, Measurable fun G => max (t * V - fr t G z) 0 ^ pe := fun z =>
    ((measurable_const.sub (fr_meas t z)).max measurable_const).pow_const pe
  have hi : ∀ z, Integrable (fun G => max (t * V - fr t G z) 0 ^ pe) (pastLaw ρ t) := fun z => by
    rw [hV]; exact fr_pow_int hcρ hα t z
  have hshift : ∀ z, ∫ G, max (t * V - fr t G z) 0 ^ pe ∂(pastLaw ρ t) =
      ∫ G, max (t * V - fr t G 0) 0 ^ pe ∂(pastLaw ρ t) := fun z =>
    fr_shift_pt hcρ t z (ψ := fun x => max (t * V - x) 0 ^ pe)
      (((measurable_const.sub measurable_id).max measurable_const).pow_const pe)
  have hc : ∀ z, ∫ G, |max (t * V - fr t G z) 0 ^ pe| ∂(pastLaw ρ t) ≤
      ∫ G, max (t * V - fr t G 0) 0 ^ pe ∂(pastLaw ρ t) := fun z => by
    have e : ∫ G, |max (t * V - fr t G z) 0 ^ pe| ∂(pastLaw ρ t) =
        ∫ G, max (t * V - fr t G z) 0 ^ pe ∂(pastLaw ρ t) :=
      integral_congr_ae (ae_of_all _ fun G => abs_of_nonneg (pow_nonneg (le_max_right _ _) _))
    rw [e, hshift z]
  obtain ⟨K, hKd⟩ : ∃ K : Film → ℤ, K = fun H => zch t c (gwin t j H) j := ⟨_, rfl⟩
  have hK : Measurable K := by
    rw [hKd]; exact zch_meas t c (W := fun H => gwin t j H) (fun i => gwin_meas t j i) j
  have hP := wdep_integrable (μ := pastLaw ρ t) (ν := ρ)
    (u := fun z G => max (t * V - fr t G z) 0 ^ pe) hu hi hc hK (ψ := fun _ => (1:ℝ))
    measurable_const (fun _ => by simp)
  have hF1 := wdep_meas (u := fun z G => max (t * V - fr t G z) 0 ^ pe) hu hK
    (ψ := fun _ => (1:ℝ)) measurable_const
  have hmp := win_split hcρ t hj
  have h1 : ∫ f, Vw t V c m j f ^ pe ∂ρ = ∫ G, max (t * V - fr t G 0) 0 ^ pe ∂(pastLaw ρ t) := by
    calc ∫ f, Vw t V c m j f ^ pe ∂ρ
        = ∫ f, (fun _ => (1:ℝ)) (late (cutT t m 0 j) f) *
            (fun z G => max (t * V - fr t G z) 0 ^ pe) (K (late (cutT t m 0 j) f))
              (winsAt t m 0 f j) ∂ρ :=
          integral_congr_ae (ae_of_all _ fun f => by
            rw [hKd]; simp only [one_mul]; unfold Vw; rw [zch_late t c hj.le f])
      _ = ∫ p : Film × Film, (fun _ => (1:ℝ)) p.2 *
            (fun z G => max (t * V - fr t G z) 0 ^ pe) (K p.2) p.1 ∂((pastLaw ρ t).prod ρ) :=
          mp_integral hmp hF1
      _ = (∫ H, (fun _ => (1:ℝ)) H ∂ρ) * ∫ G, max (t * V - fr t G 0) 0 ^ pe ∂(pastLaw ρ t) :=
          fac_prod (Ψ := fun _ => (1:ℝ)) (K := K)
            (u := fun z G => max (t * V - fr t G z) 0 ^ pe) hshift hP
      _ = _ := by simp
  rw [h1]
  have hm0 : Measurable fun G => max (t * V - fr t G 0) 0 ^ pe := hu 0
  have h2 : ∫ G, max (t * V - fr t G 0) 0 ^ pe ∂(pastLaw ρ t) =
      ∫ f, max (t * V - fr t (early t f) 0) 0 ^ pe ∂ρ :=
    integral_map (early_meas t).aemeasurable hm0.aestronglyMeasurable
  rw [h2]
  refine integral_congr_ae ?_
  filter_upwards [film_ready hcρ] with f hf
  have e : fr t (early t f) 0 = flat frames flags t 0 f := by rw [← prof_flat hf]; rfl
  rw [e]
  rfl

/-- (5) E(V_j / M_r)^80 ≤ m^{−5} for r = m t, 1 ≤ t ≤ T. Integrability is separate:
`Vw_int` in MomentWinners. -/
theorem Vw_size (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ)) {T : ℝ} {t : Time}
    (h1 : 1 ≤ (t:ℝ)) (htT : (t:ℝ) ≤ T) (c : Bool) {m j : ℕ} (hm : 1 ≤ m) (hj : j < m) :
    ∫ f, (Vw t (velocity ρ frames (marks ∘ flags) 0) c m j f /
        Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T (cut t m)) ^ pe ∂ρ ≤
      1 / (m:ℝ) ^ 5 := by
  obtain ⟨V, hV⟩ : ∃ V, V = velocity ρ frames (marks ∘ flags) 0 := ⟨_, rfl⟩
  have hmean := Vw_mean hcρ hα t c hj
  rw [← hV] at hmean ⊢
  have hY : ∫ f, Yr frames flags V t f ^ pe ∂ρ ≤ Mr ρ frames flags V T t ^ pe := by
    have h := moment_le_of_pnorm_le (pnorm_le_Mr hcρ hα h1 htT).2
    rw [Real.toNNReal_coe, ← hV] at h
    refine le_trans (le_of_eq ?_) h
    exact integral_congr_ae (ae_of_all _ fun f => by simp only; rw [abs_of_nonneg (Yr_nonneg _ _ _)])
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hr : ((cut t m : Time) : ℝ) = m * t := cut_coe t m
  have hMt : 0 < Mr ρ frames flags V T t := by rw [hV]; exact Mr_pos' T (by linarith)
  have hMr : Mr ρ frames flags V T (cut t m) ^ pe = (m:ℝ) ^ 5 * Mr ρ frames flags V T t ^ pe := by
    rw [hV, Mr_pow T (by positivity), Mr_pow T (by positivity), hr, mul_pow]; ring
  have hMtp : 0 < Mr ρ frames flags V T t ^ pe := pow_pos hMt _
  have hm5 : (0:ℝ) < (m:ℝ) ^ 5 := by positivity
  have e : (fun f => (Vw t V c m j f / Mr ρ frames flags V T (cut t m)) ^ pe) =
      fun f => Vw t V c m j f ^ pe / Mr ρ frames flags V T (cut t m) ^ pe := by
    funext f; rw [div_pow]
  rw [e, integral_div, hmean, hMr, div_le_div_iff₀ (by positivity) hm5]
  calc (∫ f, Yr frames flags V t f ^ pe ∂ρ) * (m:ℝ) ^ 5
      ≤ Mr ρ frames flags V T t ^ pe * (m:ℝ) ^ 5 := by gcongr
    _ = 1 * ((m:ℝ) ^ 5 * Mr ρ frames flags V T t ^ pe) := by ring

end Film

end TetrominoDeposition.Cell.Edge
