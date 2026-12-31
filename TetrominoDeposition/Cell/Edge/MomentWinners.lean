/-
Le Chen. The edge chord, module 12 (moments), part 4: the winners for Y_r (Book, Chapter 14,
"For Y_r join flat winners backwards on the pieces. Their positive shortfalls are independent
by translation and fresh clocks").

Split [0, r], r = m t, into the m windows `winsAt t m 0 f j`, newest first (window j is the
film over [(m−1−j) t, (m−j) t]).
(1) The winner chain (`zch`): z_0 = 0 and z_{j+1} = tsel c t (window j) z_j. It reads only the
windows before j (`zch_congr`).
(2) The telescoping (`chain_tele`, `fr_tele`): by the nonnegative excess (`exc_nonneg`),
f_r(0) ≥ Σ_{j<m} fr t (window j) z_j; hence Y_r ≤ Σ_{j<m} V_j with
V_j = (t v − fr t (window j) z_j)₊ (`Yr_le_winners`).
(3) Integrability (`fr_pow_int`, `Vw_int`) and the sequential factorization
E[(Σ_{i<j} V_i/M)^{p−k} (V_j/M)^k] = E(Σ_{i<j} V_i/M)^{p−k} · E(V_j/M)^k (`Vw_fac`), the
hypothesis hfac of `pieces_small`: z_j and the newer terms are read on the film after window j,
window j is fresh (`win_split`), and the law of fr at a site does not depend on the site
(`fr_shift_pt`). The in-probability inputs are not used here.
-/
module

public import TetrominoDeposition.Cell.Edge.MomentPieces

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace TetrominoDeposition.Cell.Edge

open Graphical Chord

/-! ### A product with a site read on the second factor -/

/-- Fubini with a site K read on the second factor, when the mean of u z does not depend on z. -/
lemma fac_prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
    {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {u : ℤ → X → ℝ} {c : ℝ}
    (hc : ∀ z, ∫ x, u z x ∂μ = c) {K : Y → ℤ} {Ψ : Y → ℝ}
    (hI : Integrable (fun p : X × Y => Ψ p.2 * u (K p.2) p.1) (μ.prod ν)) :
    ∫ p : X × Y, Ψ p.2 * u (K p.2) p.1 ∂(μ.prod ν) = (∫ y, Ψ y ∂ν) * c := by
  rw [integral_prod_symm _ hI]
  simp only [integral_const_mul, hc]
  rw [integral_mul_const]

lemma sum_pow_int_lt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {w : ℕ → Ω → ℝ} {p : ℕ}
    (hp : 1 ≤ p) {j : ℕ} (h0 : ∀ i < j, ∀ ω, 0 ≤ w i ω) (hm : ∀ i < j, Measurable (w i))
    (hi : ∀ i < j, Integrable (fun ω => w i ω ^ p) μ) :
    Integrable (fun ω => (∑ i ∈ range j, w i ω) ^ p) μ := by
  induction j with
  | zero =>
    have e : (fun ω => (∑ i ∈ range 0, w i ω) ^ p) = fun _ => (0:ℝ) := by
      funext ω; simp [zero_pow (show p ≠ 0 by omega)]
    rw [e]; exact integrable_zero _ _ _
  | succ j ih =>
    have e : (fun ω => (∑ i ∈ range (j + 1), w i ω) ^ p) =
        fun ω => ((∑ i ∈ range j, w i ω) + w j ω) ^ p := by
      funext ω; rw [sum_range_succ]
    rw [e]
    exact int_add_pow (fun ω => sum_nonneg fun i hi => h0 i (by have := mem_range.mp hi; omega) ω)
      (h0 j (by omega)) (Finset.measurable_fun_sum _ fun i hi =>
        hm i (by have := mem_range.mp hi; omega)) (hm j (by omega))
      (ih (fun i hi2 => h0 i (by omega)) (fun i hi2 => hm i (by omega))
        (fun i hi2 => hi i (by omega)))
      (hi j (by omega))

/-! ### (1) The winner chain -/

/-- The winner chain on a sequence of windows: z_0 = 0, z_{j+1} = tsel c t (W j) z_j. -/
def zch (t : Time) (c : Bool) (W : ℕ → Film) : ℕ → ℤ
  | 0 => 0
  | j + 1 => tsel c t (W j) (zch t c W j)

lemma zch_congr (t : Time) (c : Bool) {W W' : ℕ → Film} {j : ℕ} (h : ∀ i < j, W i = W' i) :
    zch t c W j = zch t c W' j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [zch]
    rw [h j (by omega), ih fun i hi => h i (by omega)]

lemma zch_meas (t : Time) (c : Bool) {Y : Type*} [MeasurableSpace Y] {W : Y → ℕ → Film}
    (hW : ∀ i, Measurable fun y => W y i) (j : ℕ) : Measurable fun y => zch t c (W y) j := by
  induction j with
  | zero => exact measurable_const
  | succ j ih =>
    have e : (fun y => zch t c (W y) (j + 1)) =
        (fun q : Film × ℤ => tsel c t q.1 q.2) ∘ (fun y => (W y j, zch t c (W y) j)) := by
      funext y; simp only [zch, Function.comp]
    rw [e]
    exact (tsel_meas₂ c t).comp ((hW j).prodMk ih)

/-! ### (2) The telescoping -/

section Tele

variable {f : Film}

/-- (2) f at the top ≥ f at the cut k along the chain + the flat rewards of the k newest
windows. -/
theorem chain_tele (hf : readyFilm f) (t : Time) (c : Bool) {m : ℕ}
    (hl : ∀ i, readyFilm (late (0 + tau t m i) f)) :
    ∀ k, k ≤ m → prof (cutT t m 0 k) (zch t c (winsAt t m 0 f) k) f +
      ∑ j ∈ range k, fr t (winsAt t m 0 f j) (zch t c (winsAt t m 0 f) j) ≤
        prof (cutT t m 0 0) 0 f := by
  intro k
  induction k with
  | zero => intro _; simp [zch]
  | succ k ih =>
    intro hk
    have h := exc_nonneg hf (hl k) t c (zch t c (winsAt t m 0 f) k)
    have e1 : 0 + tau t m k + t = cutT t m 0 k := (cutT_eq t m 0 (by omega)).symm
    have e2 : 0 + tau t m k = cutT t m 0 (k + 1) := (cutT_succ t m 0 (by omega)).symm
    have e3 : excerpt (0 + tau t m k) t f = winsAt t m 0 f k := rfl
    unfold exc at h
    rw [e3, e1] at h
    rw [e2] at h
    have e4 : tsel c t (winsAt t m 0 f k) (zch t c (winsAt t m 0 f) k) =
        zch t c (winsAt t m 0 f) (k + 1) := rfl
    rw [e4] at h
    have hih := ih (by omega)
    rw [sum_range_succ]
    linarith

lemma cutT_zero_eq (t : Time) (m : ℕ) : cutT t m 0 0 = cut t m := by
  simp [cutT, cut]

/-- (2) f_r(0) ≥ Σ_{j<m} fr t (window j) z_j, r = m t. -/
theorem fr_tele (hf : readyFilm f) (t : Time) (c : Bool) (n : ℕ)
    (hl : ∀ i, readyFilm (late (0 + tau t (n + 1) i) f)) :
    ∑ j ∈ range (n + 1), fr t (winsAt t (n + 1) 0 f j) (zch t c (winsAt t (n + 1) 0 f) j) ≤
      prof (cut t (n + 1)) 0 f := by
  have h := chain_tele hf t c hl n (by omega)
  rw [cutT_zero_eq] at h
  have e1 : cutT t (n + 1) 0 n = t := by simp [cutT]
  have e2 : winsAt t (n + 1) 0 f n = early t f := by
    simp [winsAt, tau, excerpt_zero']
  have e3 : prof (cutT t (n + 1) 0 n) (zch t c (winsAt t (n + 1) 0 f) n) f =
      fr t (winsAt t (n + 1) 0 f n) (zch t c (winsAt t (n + 1) 0 f) n) := by
    rw [e1, e2]; rfl
  rw [e3] at h
  rw [sum_range_succ]
  linarith

/-- The positive shortfall of window j along the winner chain. -/
def Vw (t : Time) (v : ℝ) (c : Bool) (m j : ℕ) (f : Film) : ℝ :=
  max (t * v - fr t (winsAt t m 0 f j) (zch t c (winsAt t m 0 f) j)) 0

lemma Vw_nonneg (t : Time) (v : ℝ) (c : Bool) (m j : ℕ) (f : Film) : 0 ≤ Vw t v c m j f :=
  le_max_right _ _

lemma Vw_meas (t : Time) (v : ℝ) (c : Bool) (m j : ℕ) : Measurable (Vw t v c m j) := by
  have h := (fr_meas₂ t).comp ((winsAt_meas t m 0 j).prodMk
    (zch_meas t c (W := fun f => winsAt t m 0 f) (fun i => winsAt_meas t m 0 i) j))
  exact (measurable_const.sub h).max measurable_const

/-- (2) On a ready film with ready late parts, Y_r ≤ Σ_{j<m} V_j, r = m t. -/
theorem Yr_le_winners (hf : readyFilm f) (t : Time) (v : ℝ) (c : Bool) {m : ℕ} (hm : 1 ≤ m)
    (hl : ∀ i, readyFilm (late (0 + tau t m i) f)) :
    Yr frames flags v (cut t m) f ≤ ∑ j ∈ range m, Vw t v c m j f := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have h := fr_tele hf t c n hl
  unfold Yr
  rw [← prof_flat hf]
  refine max_le ?_ (sum_nonneg fun j _ => Vw_nonneg _ _ _ _ _ _)
  have e : ((cut t (n + 1) : Time) : ℝ) * v = ∑ j ∈ range (n + 1), (t:ℝ) * v := by
    rw [cut_coe, sum_const, card_range, nsmul_eq_mul]; ring
  rw [e]
  have h2 : ∑ j ∈ range (n + 1), ((t:ℝ) * v -
      fr t (winsAt t (n + 1) 0 f j) (zch t c (winsAt t (n + 1) 0 f) j)) ≤
      ∑ j ∈ range (n + 1), Vw t v c (n + 1) j f :=
    sum_le_sum fun j _ => le_max_left _ _
  rw [sum_sub_distrib] at h2
  linarith

end Tele

/-! ### (3) Integrability and the sequential factorization -/

section Fac

variable {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]

/-- (3) The p-th power of the shortfall of fr at a site is integrable under the past law. -/
lemma fr_pow_int (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ)) (t : Time) (z : ℤ) :
    Integrable (fun G => max (t * velocity ρ frames (marks ∘ flags) 0 - fr t G z) 0 ^ pe)
      (pastLaw ρ t) := by
  obtain ⟨V, hV⟩ : ∃ V, V = velocity ρ frames (marks ∘ flags) 0 := ⟨_, rfl⟩
  rw [← hV]
  have hm : Measurable fun G => max (t * V - fr t G z) 0 ^ pe :=
    ((measurable_const.sub (fr_meas t z)).max measurable_const).pow_const pe
  show Integrable _ (ρ.map (early t))
  rw [integrable_map_measure hm.aestronglyMeasurable (early_meas t).aemeasurable]
  obtain ⟨C, -, hfl⟩ := flat_high hcρ hα
  have hI := (hfl t z).1
  rw [← hV] at hI
  refine ((integrable_const (1:ℝ)).add hI).mono' (hm.comp (early_meas t)).aestronglyMeasurable ?_
  filter_upwards [film_ready hcρ] with f hf
  have e : fr t (early t f) z = flat frames flags t z f := by rw [← prof_flat hf]; rfl
  show ‖max (t * V - fr t (early t f) z) 0 ^ pe‖ ≤ 1 + |flat frames flags t z f - t * V| ^ (2 * pe)
  rw [Real.norm_of_nonneg (pow_nonneg (le_max_right _ _) _), e]
  have h1 : max (t * V - flat frames flags t z f) 0 ≤ |flat frames flags t z f - t * V| :=
    max_le (by rw [abs_sub_comm]; exact le_abs_self _) (abs_nonneg _)
  calc max (t * V - flat frames flags t z f) 0 ^ pe ≤ |flat frames flags t z f - t * V| ^ pe :=
        pow_le_pow_left₀ (le_max_right _ _) h1 pe
    _ ≤ 1 + |flat frames flags t z f - t * V| ^ (2 * pe) :=
        pow_le_one_add_pow (abs_nonneg _) (by norm_num [pe])

/-- The windows before j and the site z_j, read on the film after window j. -/
lemma Vw_late (t : Time) (v : ℝ) (c : Bool) {m i j : ℕ} (hij : i < j) (hjm : j ≤ m) (f : Film) :
    Vw t v c m i f = max (t * v - fr t (gwin t j (late (cutT t m 0 j) f) i)
      (zch t c (gwin t j (late (cutT t m 0 j) f)) i)) 0 := by
  unfold Vw
  rw [winsAt_fac t m 0 f hij hjm,
    zch_congr t c (W := fun i => winsAt t m 0 f i)
      (W' := gwin t j (late (cutT t m 0 j) f)) fun i' hi' => winsAt_fac t m 0 f (by omega) hjm]

lemma zch_late (t : Time) (c : Bool) {m j : ℕ} (hjm : j ≤ m) (f : Film) :
    zch t c (winsAt t m 0 f) j = zch t c (gwin t j (late (cutT t m 0 j) f)) j :=
  zch_congr t c (W := fun i => winsAt t m 0 f i) fun _ hi => winsAt_fac t m 0 f hi hjm

/-- (3) The p-th power of a shortfall is integrable. -/
theorem Vw_int (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ)) (t : Time) (c : Bool)
    {m j : ℕ} (hj : j < m) :
    Integrable (fun f => Vw t (velocity ρ frames (marks ∘ flags) 0) c m j f ^ pe) ρ := by
  obtain ⟨V, hV⟩ : ∃ V, V = velocity ρ frames (marks ∘ flags) 0 := ⟨_, rfl⟩
  rw [← hV]
  have hu : ∀ z, Measurable fun G => max (t * V - fr t G z) 0 ^ pe := fun z =>
    ((measurable_const.sub (fr_meas t z)).max measurable_const).pow_const pe
  have hi : ∀ z, Integrable (fun G => max (t * V - fr t G z) 0 ^ pe) (pastLaw ρ t) := fun z => by
    rw [hV]; exact fr_pow_int hcρ hα t z
  have hc : ∀ z, ∫ G, |max (t * V - fr t G z) 0 ^ pe| ∂(pastLaw ρ t) ≤
      ∫ G, max (t * V - fr t G 0) 0 ^ pe ∂(pastLaw ρ t) := fun z => by
    have e : ∫ G, |max (t * V - fr t G z) 0 ^ pe| ∂(pastLaw ρ t) =
        ∫ G, max (t * V - fr t G z) 0 ^ pe ∂(pastLaw ρ t) :=
      integral_congr_ae (ae_of_all _ fun G => abs_of_nonneg (pow_nonneg (le_max_right _ _) _))
    rw [e, fr_shift_pt hcρ t z (ψ := fun x => max (t * V - x) 0 ^ pe)
      (((measurable_const.sub measurable_id).max measurable_const).pow_const pe)]
  have hK : Measurable fun H => zch t c (gwin t j H) j :=
    zch_meas t c (W := fun H => gwin t j H) (fun i => gwin_meas t j i) j
  have hP := wdep_integrable (μ := pastLaw ρ t) (ν := ρ)
    (u := fun z G => max (t * V - fr t G z) 0 ^ pe) hu hi hc hK (ψ := fun _ => (1:ℝ))
    measurable_const (fun _ => by simp)
  have h := (win_split hcρ t hj).integrable_comp_of_integrable hP
  refine h.congr (ae_of_all _ fun f => ?_)
  simp only [Function.comp, one_mul]
  unfold Vw
  rw [zch_late t c hj.le f]

/-- (3) The sequential factorization: the hypothesis hfac of `pieces_small` for the
normalized shortfalls w_j = V_j / M (with p = 80). -/
theorem Vw_fac (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ)) (t : Time) (c : Bool)
    {m j : ℕ} (hj : j < m) {M : ℝ} (hM : 0 ≤ M) {k : ℕ} (hk : k ≤ pe) :
    ∫ f, (∑ i ∈ range j, Vw t (velocity ρ frames (marks ∘ flags) 0) c m i f / M) ^ (pe - k) *
        (Vw t (velocity ρ frames (marks ∘ flags) 0) c m j f / M) ^ k ∂ρ =
      (∫ f, (∑ i ∈ range j, Vw t (velocity ρ frames (marks ∘ flags) 0) c m i f / M) ^ (pe - k)
        ∂ρ) * ∫ f, (Vw t (velocity ρ frames (marks ∘ flags) 0) c m j f / M) ^ k ∂ρ := by
  obtain ⟨V, hV⟩ : ∃ V, V = velocity ρ frames (marks ∘ flags) 0 := ⟨_, rfl⟩
  rw [← hV]
  -- the pieces read on the film after window j
  obtain ⟨u, hud⟩ : ∃ u : ℤ → Film → ℝ, u = fun z G => (max (t * V - fr t G z) 0 / M) ^ k :=
    ⟨_, rfl⟩
  obtain ⟨Ψ, hΨd⟩ : ∃ Ψ : Film → ℝ, Ψ = fun H => (∑ i ∈ range j,
      max (t * V - fr t (gwin t j H i) (zch t c (gwin t j H) i)) 0 / M) ^ (pe - k) := ⟨_, rfl⟩
  obtain ⟨K, hKd⟩ : ∃ K : Film → ℤ, K = fun H => zch t c (gwin t j H) j := ⟨_, rfl⟩
  have hu : ∀ z, Measurable (u z) := fun z => by
    rw [hud]
    exact (((measurable_const.sub (fr_meas t z)).max measurable_const).div_const M).pow_const k
  have hK : Measurable K := by
    rw [hKd]; exact zch_meas t c (W := fun H => gwin t j H) (fun i => gwin_meas t j i) j
  have hΨ : Measurable Ψ := by
    rw [hΨd]
    refine (Finset.measurable_fun_sum _ fun i _ => ?_).pow_const _
    have h := (fr_meas₂ t).comp ((gwin_meas t j i).prodMk
      (zch_meas t c (W := fun H => gwin t j H) (fun i => gwin_meas t j i) i))
    exact ((measurable_const.sub h).max measurable_const).div_const M
  have hF : Measurable fun p : Film × Film => Ψ p.2 * u (K p.2) p.1 := wdep_meas hu hK hΨ
  have hF1 : Measurable fun p : Film × Film => (fun _ => (1:ℝ)) p.2 * u (K p.2) p.1 :=
    wdep_meas hu hK measurable_const
  -- the identities on the film
  have hS : ∀ f, (∑ i ∈ range j, Vw t V c m i f / M) ^ (pe - k) = Ψ (late (cutT t m 0 j) f) :=
    fun f => by
      rw [hΨd]
      simp only
      congr 1
      exact sum_congr rfl fun i hi => by rw [Vw_late t V c (mem_range.mp hi) hj.le f]
  have hw : ∀ f, (Vw t V c m j f / M) ^ k =
      u (K (late (cutT t m 0 j) f)) (winsAt t m 0 f j) := fun f => by
    rw [hud, hKd]
    simp only
    unfold Vw
    rw [zch_late t c hj.le f]
  -- the mean of u z does not depend on z
  have hc : ∀ z, ∫ G, u z G ∂(pastLaw ρ t) = ∫ G, u 0 G ∂(pastLaw ρ t) := fun z => by
    rw [hud]
    exact fr_shift_pt hcρ t z (ψ := fun x => (max (t * V - x) 0 / M) ^ k)
      ((((measurable_const.sub measurable_id).max measurable_const).div_const M).pow_const k)
  -- integrability on the film
  have hVi : ∀ i, i < m → Integrable (fun f => (Vw t V c m i f / M) ^ pe) ρ := fun i hi => by
    have h := (Vw_int hcρ hα t c hi).div_const (M ^ pe)
    rw [← hV] at h
    refine h.congr (ae_of_all _ fun f => ?_)
    simp only [div_pow]
  have hw0 : ∀ i f, 0 ≤ Vw t V c m i f / M := fun i f => div_nonneg (Vw_nonneg _ _ _ _ _ _) hM
  have hSi : Integrable (fun f => (∑ i ∈ range j, Vw t V c m i f / M) ^ pe) ρ :=
    sum_pow_int_lt (w := fun i f => Vw t V c m i f / M) (by norm_num [pe])
      (fun i _ f => hw0 i f) (fun i _ => (Vw_meas t V c m i).div_const M)
      (fun i hi => hVi i (by omega))
  have hprod : Integrable (fun f => (∑ i ∈ range j, Vw t V c m i f / M) ^ (pe - k) *
      (Vw t V c m j f / M) ^ k) ρ :=
    int_pow_mul (f := fun f => ∑ i ∈ range j, Vw t V c m i f / M)
      (g := fun f => Vw t V c m j f / M) (fun f => sum_nonneg fun i _ => hw0 i f) (hw0 j)
      (Finset.measurable_fun_sum _ fun i _ => (Vw_meas t V c m i).div_const M)
      ((Vw_meas t V c m j).div_const M) hSi (hVi j hj) (Nat.sub_add_cancel hk)
  have hwk : Integrable (fun f => (Vw t V c m j f / M) ^ k) ρ :=
    int_pow_le (hw0 j) ((Vw_meas t V c m j).div_const M) (hVi j hj) hk
  have hmp := win_split hcρ t hj
  have hI : Integrable (fun p : Film × Film => Ψ p.2 * u (K p.2) p.1) ((pastLaw ρ t).prod ρ) := by
    refine (hmp.integrable_comp hF.aestronglyMeasurable).mp
      (hprod.congr (ae_of_all _ fun f => ?_))
    simp only [Function.comp]
    rw [hS f, hw f]
  have hI1 : Integrable (fun p : Film × Film => (fun _ => (1:ℝ)) p.2 * u (K p.2) p.1)
      ((pastLaw ρ t).prod ρ) := by
    refine (hmp.integrable_comp hF1.aestronglyMeasurable).mp
      (hwk.congr (ae_of_all _ fun f => ?_))
    simp only [Function.comp, one_mul]
    rw [hw f]
  have L : ∫ f, (∑ i ∈ range j, Vw t V c m i f / M) ^ (pe - k) * (Vw t V c m j f / M) ^ k ∂ρ =
      (∫ H, Ψ H ∂ρ) * ∫ G, u 0 G ∂(pastLaw ρ t) := by
    calc _ = ∫ f, Ψ (late (cutT t m 0 j) f) * u (K (late (cutT t m 0 j) f)) (winsAt t m 0 f j) ∂ρ :=
          integral_congr_ae (ae_of_all _ fun f => by simp only; rw [hS f, hw f])
      _ = ∫ p : Film × Film, Ψ p.2 * u (K p.2) p.1 ∂((pastLaw ρ t).prod ρ) := mp_integral hmp hF
      _ = _ := fac_prod hc hI
  have R1 : ∫ f, (∑ i ∈ range j, Vw t V c m i f / M) ^ (pe - k) ∂ρ = ∫ H, Ψ H ∂ρ := by
    calc _ = ∫ f, Ψ (late (cutT t m 0 j) f) ∂ρ :=
          integral_congr_ae (ae_of_all _ fun f => by simp only; rw [hS f])
      _ = _ := mp_integral (late_mp hcρ _) hΨ
  have R2 : ∫ f, (Vw t V c m j f / M) ^ k ∂ρ = ∫ G, u 0 G ∂(pastLaw ρ t) := by
    calc _ = ∫ f, (fun _ => (1:ℝ)) (late (cutT t m 0 j) f) *
          u (K (late (cutT t m 0 j) f)) (winsAt t m 0 f j) ∂ρ :=
          integral_congr_ae (ae_of_all _ fun f => by simp only [one_mul]; rw [hw f])
      _ = ∫ p : Film × Film, (fun _ => (1:ℝ)) p.2 * u (K p.2) p.1 ∂((pastLaw ρ t).prod ρ) :=
          mp_integral hmp hF1
      _ = (∫ H, (fun _ => (1:ℝ)) H ∂ρ) * ∫ G, u 0 G ∂(pastLaw ρ t) :=
          fac_prod (Ψ := fun _ => (1:ℝ)) (K := K) hc hI1
      _ = _ := by simp
  rw [L, R1, R2]

end Fac

end TetrominoDeposition.Cell.Edge
