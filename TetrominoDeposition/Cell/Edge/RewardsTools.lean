/-
Le Chen. The edge chord, module 10 (paired flat winners), part 10: tools for the rewards bound
E:power-edge-rewards (Book, Chapter 14).
- The excess h'(x) − h(Z) − F over one window is nonnegative (`exc_nonneg`), at any site.
- A family on the earlier film read at a site of the later film, with a bounded weight read on
  the later film (`wdep_integral`): the weight and the site are integrated against the mean of
  the family, as in the book's "conditional on them".
- The means used by the bound: the excess has mean m(t + r) − m(t) − m(r) at a site read on
  the film after t + r (`exc_mean`); the profile difference at two such sites has the mean
  absolute difference at their distance (`bot_mean`); the separation step has mean zero
  (`step_zero`).
- Pathwise, for the paired chain: telescoping of the heights along the two paths up to the
  stopping step, and the bound |D_n| ≤ |top| + |bottom at τ ∧ n| + Σ excesses (`path_bound`).
-/
module

public import TetrominoDeposition.Cell.Edge.PairedMart

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped NNReal ENNReal Topology Nat

namespace TetrominoDeposition.Cell.Edge

open Graphical Chord

lemma abs_sub_le_add (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  have h := abs_add_le a (-b)
  rwa [abs_neg, ← sub_eq_add_neg] at h

/-! ### The excess over one window -/

section Join

variable {f : Film}

/-- `flat_join` at a general output site x. -/
lemma flat_join_at (hf : readyFilm f) {s r' : Time} {y x q : ℤ}
    (hq : probe (initialWindow r') y x q (tape (early r' (late s f)))) :
    pathTop s (early s f) y + q ≤ pathTop (s + r') (early (s + r') f) x := by
  obtain ⟨z, v, hv, hL⟩ := flat_attain hf s y
  have hq' : (q : WithBot ℤ) ≤ passage (frames f) f.val.2 s (s + r') y x :=
    (probe_excerpt hf s r' y x q).mp hq
  have hj := join_bound (b := f.val.2) (x := z) (z := y) (y := x) hf.1
    (bot_le : (0 : Time) ≤ s) (le_self_add : s ≤ s + r')
  have hsum : ((v + q : ℤ) : WithBot ℤ) ≤ passage (frames f) f.val.2 0 (s + r') z x := by
    calc ((v + q : ℤ) : WithBot ℤ) = (v : WithBot ℤ) + (q : WithBot ℤ) := by push_cast; rfl
      _ ≤ passage (frames f) f.val.2 0 s z y + passage (frames f) f.val.2 s (s + r') y x := by
          rw [hv]; exact add_le_add le_rfl hq'
      _ ≤ _ := hj
  have hne : passage (frames f) f.val.2 0 (s + r') z x ≠ ⊥ :=
    ne_bot_of_le_ne_bot WithBot.coe_ne_bot hsum
  obtain ⟨w, hw⟩ := WithBot.ne_bot_iff_exists.mp hne
  have hvw : v + q ≤ w := by rw [← hw] at hsum; exact_mod_cast hsum
  have htop := passage_le_top hf hw.symm
  rw [hL]
  have : ((v + q : ℤ) : ℝ) ≤ w := by exact_mod_cast hvw
  push_cast at this
  linarith

/-- The excess at the output x over the window [t, t + r]: h'(x) − h(Z) − F, with h the profile at
t, h' the profile at t + r, Z the chosen start into x under the tie rule c and F the flat
reward into x. -/
def exc (r : Time) (c : Bool) (t : Time) (f : Film) (x : ℤ) : ℝ :=
  prof (t + r) x f - prof t (tsel c r (excerpt t r f) x) f - fr r (excerpt t r f) x

/-- The excess is nonnegative. -/
lemma exc_nonneg (hf : readyFilm f) {t : Time} (hg : readyFilm (late t f)) (r : Time) (c : Bool)
    (x : ℤ) : 0 ≤ exc r c t f x := by
  obtain ⟨hw, -⟩ := tsel_spec hg c r x
  obtain ⟨q, hq, hqfr, -⟩ := isWin_fr hg hw
  have hp : probe (initialWindow r) (tsel c r (early r (late t f)) x) x q
      (tape (early r (late t f))) :=
    (probe_early_iff hg r _ x q).mpr (le_of_eq hq.symm)
  have h := flat_join_at hf hp
  have e : fr r (excerpt t r f) x = (q : ℝ) := hqfr.symm
  have e1 : prof t (tsel c r (excerpt t r f) x) f =
      pathTop t (early t f) (tsel c r (early r (late t f)) x) := rfl
  have e2 : prof (t + r) x f = pathTop (t + r) (early (t + r) f) x := rfl
  unfold exc
  rw [e, e1, e2]
  linarith

end Join

/-! ### A family read at a site, with a weight -/

section Dep

variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace ι]
  [Countable ι] [MeasurableSingletonClass ι] {μ : Measure X} {ν : Measure Y}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma wdep_meas {u : ι → X → ℝ} (hu : ∀ z, Measurable (u z)) {K : Y → ι} (hK : Measurable K)
    {ψ : Y → ℝ} (hψ : Measurable ψ) : Measurable fun p : X × Y => ψ p.2 * u (K p.2) p.1 := by
  have h1 : Measurable fun q : X × ι => u q.2 q.1 :=
    measurable_from_prod_countable_left fun z => hu z
  have h2 : Measurable ((fun q : X × ι => u q.2 q.1) ∘ fun p : X × Y => (p.1, K p.2)) :=
    h1.comp (measurable_fst.prodMk (hK.comp measurable_snd))
  exact (hψ.comp measurable_snd).mul h2

lemma wdep_integrable {u : ι → X → ℝ} (hu : ∀ z, Measurable (u z))
    (hi : ∀ z, Integrable (u z) μ) {c : ℝ} (hc : ∀ z, ∫ x, |u z x| ∂μ ≤ c) {K : Y → ι}
    (hK : Measurable K) {ψ : Y → ℝ} (hψ : Measurable ψ) (hb : ∀ y, |ψ y| ≤ 1) :
    Integrable (fun p : X × Y => ψ p.2 * u (K p.2) p.1) (μ.prod ν) := by
  have h1 : Measurable fun q : X × ι => u q.2 q.1 :=
    measurable_from_prod_countable_left fun z => hu z
  have hm : Measurable fun p : X × Y => u (K p.2) p.1 :=
    h1.comp (measurable_fst.prodMk (hK.comp measurable_snd))
  have hI : Integrable (fun p : X × Y => u (K p.2) p.1) (μ.prod ν) := by
    rw [integrable_prod_iff' hm.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun y => hi (K y), ?_⟩
    have hm2 : Measurable fun y => ∫ x, ‖u (K y) x‖ ∂μ :=
      (measurable_of_countable fun z => ∫ x, ‖u z x‖ ∂μ).comp hK
    refine (integrable_const c).mono' hm2.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun x => norm_nonneg _)]
    simpa only [Real.norm_eq_abs] using hc (K y)
  exact hI.bdd_mul (c := 1) (hψ.comp measurable_snd).aestronglyMeasurable
    (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hb p.2)

/-- The weight and the site, read on the later film, integrate against the mean of the family
on the earlier film. -/
lemma wdep_integral {u : ι → X → ℝ} (hu : ∀ z, Measurable (u z))
    (hi : ∀ z, Integrable (u z) μ) {c : ℝ} (hc : ∀ z, ∫ x, |u z x| ∂μ ≤ c) {K : Y → ι}
    (hK : Measurable K) {ψ : Y → ℝ} (hψ : Measurable ψ) (hb : ∀ y, |ψ y| ≤ 1) :
    ∫ p : X × Y, ψ p.2 * u (K p.2) p.1 ∂(μ.prod ν) = ∫ y, ψ y * ∫ x, u (K y) x ∂μ ∂ν := by
  rw [integral_prod_symm _ (wdep_integrable hu hi hc hK hψ hb)]
  simp only [integral_const_mul]

end Dep

/-! ### Means on the film -/

section Means

variable {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]

/-- The profile at u, read at a site of the film after u, is integrable. -/
lemma cut_int (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ)) (u : Time) {K : Film → ℤ}
    (hK : Measurable K) : Integrable (fun f => prof u (K (late u f)) f) ρ := by
  have hZm := dep_meas (Y := Film) (u := fun z e => pathTop u e z) (fun z => pathTop_meas u z) hK
  have hZp := dep_integrable (μ := pastLaw ρ u) (ν := ρ) (u := fun z e => pathTop u e z)
    (fun z => pathTop_meas u z) (past_int hcρ hα u) (past_abs hcρ u) hK
  have h3 := ((split_film hcρ u).integrable_comp hZm.aestronglyMeasurable).mpr hZp
  exact h3

/-- The profile at u, read at a site of the film after u, has the mean of the profile. -/
lemma cut_mean (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ)) (u : Time) {K : Film → ℤ}
    (hK : Measurable K) : ∫ f, prof u (K (late u f)) f ∂ρ = ∫ f, prof u 0 f ∂ρ := by
  have hZm := dep_meas (Y := Film) (u := fun z e => pathTop u e z) (fun z => pathTop_meas u z) hK
  have h := mp_integral (split_film hcρ u) hZm
  rw [dep_integral (fun z => pathTop_meas u z) (past_int hcρ hα u) (past_abs hcρ u) hK
    (past_mean hcρ u)] at h
  exact h

lemma cut_meas (u : Time) {K : Film → ℤ} (hK : Measurable K) :
    Measurable fun f => prof u (K (late u f)) f := by
  have h := (dep_meas (Y := Film) (u := fun z e => pathTop u e z) (fun z => pathTop_meas u z) hK)
  have h2 := h.comp (separate_meas u)
  exact h2

/-- The flat reward of the window [t, t + r], read at a site of the film after t + r, has the
mean m(r). -/
lemma win_mean (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ)) (r t : Time)
    {K : Film → ℤ} (hK : Measurable K) :
    Integrable (fun f => fr r (excerpt t r f) (K (late (t + r) f))) ρ ∧
      ∫ f, fr r (excerpt t r f) (K (late (t + r) f)) ∂ρ = ∫ f, prof r 0 f ∂ρ := by
  have e : (fun f => fr r (excerpt t r f) (K (late (t + r) f))) =
      (fun G => prof r (K (late r G)) G) ∘ late t := by
    funext f
    simp only [Function.comp_apply]
    rw [late_add]
    rfl
  have hm := cut_meas r hK
  rw [e]
  refine ⟨((late_mp hcρ t).integrable_comp hm.aestronglyMeasurable).mpr (cut_int hcρ hα r hK),
    ?_⟩
  exact (mp_integral (late_mp hcρ t) hm).trans (cut_mean hcρ hα r hK)

lemma pick_meas (c : Bool) (r : Time) {K : Film → ℤ} (hK : Measurable K) :
    Measurable fun G : Film => tsel c r (early r G) (K (late r G)) := by
  have h := (tsel_meas₂ c r).comp ((early_meas r).prodMk (hK.comp (late_meas r)))
  exact h

/-- The excess at a site read on the film after t + r has mean m(t + r) − m(t) − m(r). -/
lemma exc_mean (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ)) (r : Time) (c : Bool)
    (t : Time) {K : Film → ℤ} (hK : Measurable K) :
    Integrable (fun f => exc r c t f (K (late (t + r) f))) ρ ∧
      ∫ f, exc r c t f (K (late (t + r) f)) ∂ρ =
        ∫ f, prof (t + r) 0 f ∂ρ - ∫ f, prof t 0 f ∂ρ - ∫ f, prof r 0 f ∂ρ := by
  set K₂ : Film → ℤ := fun G => tsel c r (early r G) (K (late r G))
  have hK₂ : Measurable K₂ := pick_meas c r hK
  have e2 : (fun f => prof t (tsel c r (excerpt t r f) (K (late (t + r) f))) f) =
      fun f => prof t (K₂ (late t f)) f := by
    funext f
    simp only [K₂]
    rw [late_add]
    rfl
  have i1 := cut_int hcρ hα (t + r) hK
  have i2 : Integrable (fun f => prof t (tsel c r (excerpt t r f) (K (late (t + r) f))) f) ρ := by
    rw [e2]; exact cut_int hcρ hα t hK₂
  obtain ⟨i3, m3⟩ := win_mean hcρ hα r t hK
  have m2 : ∫ f, prof t (tsel c r (excerpt t r f) (K (late (t + r) f))) f ∂ρ =
      ∫ f, prof t 0 f ∂ρ := by
    rw [e2]; exact cut_mean hcρ hα t hK₂
  have i12 : Integrable (fun f => prof (t + r) (K (late (t + r) f)) f -
      prof t (tsel c r (excerpt t r f) (K (late (t + r) f))) f) ρ := i1.sub i2
  refine ⟨i12.sub i3, ?_⟩
  simp only [exc]
  rw [integral_sub i12 i3, integral_sub i1 i2, cut_mean hcρ hα (t + r) hK, m2, m3]

/-- The mean absolute difference of the profile at u over the distance d. -/
def gap (ρ : Measure Film) (u : Time) (d : ℤ) : ℝ := ∫ f, |prof u d f - prof u 0 f| ∂ρ

omit [IsProbabilityMeasure ρ] in
lemma gap_nn (u : Time) (d : ℤ) : 0 ≤ gap ρ u d := integral_nonneg fun _ => abs_nonneg _

/-- The profile difference at two sites read on the film after u, with a weight read there:
the mean is the weight against the mean absolute difference at their distance. -/
lemma bot_mean (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ)) (u : Time)
    {ψ : Film → ℝ} (hψ : Measurable ψ) (hb : ∀ G, |ψ G| ≤ 1) {A B : Film → ℤ}
    (hA : Measurable A) (hB : Measurable B) :
    Integrable (fun f => ψ (late u f) *
        |prof u (B (late u f)) f - prof u (A (late u f)) f|) ρ ∧
      ∫ f, ψ (late u f) * |prof u (B (late u f)) f - prof u (A (late u f)) f| ∂ρ =
        ∫ G, ψ G * gap ρ u (B G - A G) ∂ρ := by
  set w : ℤ × ℤ → Film → ℝ := fun z e => |pathTop u e z.2 - pathTop u e z.1|
  have hw : ∀ z, Measurable (w z) := fun z =>
    continuous_abs.measurable.comp ((pathTop_meas u z.2).sub (pathTop_meas u z.1))
  have hwi : ∀ z, Integrable (w z) (pastLaw ρ u) := fun z =>
    ((past_int hcρ hα u z.2).sub (past_int hcρ hα u z.1)).abs
  have hwc : ∀ z, ∫ e, |w z e| ∂(pastLaw ρ u) ≤ 2 * ∫ f, |prof u 0 f| ∂ρ := by
    intro z
    simp only [w, abs_abs]
    have j2 := (past_int hcρ hα u z.2).abs
    have j1 := (past_int hcρ hα u z.1).abs
    calc ∫ e, |pathTop u e z.2 - pathTop u e z.1| ∂(pastLaw ρ u) ≤
          ∫ e, (|pathTop u e z.2| + |pathTop u e z.1|) ∂(pastLaw ρ u) :=
          integral_mono (hwi z) (j2.add j1) fun e => abs_sub_le_add _ _
      _ = (∫ e, |pathTop u e z.2| ∂(pastLaw ρ u)) + ∫ e, |pathTop u e z.1| ∂(pastLaw ρ u) :=
          integral_add j2 j1
      _ ≤ _ := by linarith [past_abs hcρ u z.2, past_abs hcρ u z.1]
  have hK : Measurable fun G => (A G, B G) := hA.prodMk hB
  have hm := wdep_meas (X := Film) hw hK hψ
  have hint := wdep_integrable (μ := pastLaw ρ u) (ν := ρ) hw hwi hwc hK hψ hb
  refine ⟨((split_film hcρ u).integrable_comp hm.aestronglyMeasurable).mpr hint, ?_⟩
  have h := mp_integral (split_film hcρ u) hm
  rw [wdep_integral hw hwi hwc hK hψ hb] at h
  refine h.trans (integral_congr_ae (ae_of_all _ fun G => ?_))
  simp only
  congr 1
  rw [past_integral u (hw _)]
  exact prof_diff hcρ u (B G) (A G)

/-- The separation step over the window [t, t + r], at sites read on the film after t + r and with
a weight read there, has mean zero (translation and independence). -/
lemma step_zero (hcρ : MarkedClocks α ρ frames flags) {r : Time} (h1 : 1 ≤ (r:ℝ)) (c : Bool)
    (t : Time) {ψ : Film → ℝ} (hψ : Measurable ψ) (hb : ∀ G, |ψ G| ≤ 1) {A B : Film → ℤ}
    (hA : Measurable A) (hB : Measurable B) :
    Integrable (fun f => ψ (late (t + r) f) *
        (dpos c r (excerpt t r f) (A (late (t + r) f)) (B (late (t + r) f)) : ℝ)) ρ ∧
      ∫ f, ψ (late (t + r) f) *
        (dpos c r (excerpt t r f) (A (late (t + r) f)) (B (late (t + r) f)) : ℝ) ∂ρ = 0 := by
  set w : ℤ × ℤ → Film → ℝ := fun z e => (dpos c r e z.1 z.2 : ℝ)
  have hw : ∀ z, Measurable (w z) := fun z => dpos_meas c r z.1 z.2
  have hwi : ∀ z, Integrable (w z) (pastLaw ρ r) := by
    intro z
    have h := (dpos_mom hcρ h1 c z.1 z.2 1).1
    simp only [pow_one] at h
    exact (integrable_norm_iff (hw z).aestronglyMeasurable).1
      (by simpa only [Real.norm_eq_abs] using h)
  have hwc : ∀ z, ∫ e, |w z e| ∂(pastLaw ρ r) ≤ 32 * 4 ^ 1 * (1 : ℕ)! * (r:ℝ) ^ 1 := by
    intro z
    have h := (dpos_mom hcρ h1 c z.1 z.2 1).2
    simpa only [pow_one] using h
  have hK : Measurable fun G => (A G, B G) := hA.prodMk hB
  have hm := wdep_meas (X := Film) hw hK hψ
  have hint := wdep_integrable (μ := pastLaw ρ r) (ν := ρ) hw hwi hwc hK hψ hb
  have hφ : Measurable ((fun p : Film × Film => ψ p.2 * w (A p.2, B p.2) p.1) ∘ separate r) :=
    hm.comp (separate_meas r)
  have e : (fun f => ψ (late (t + r) f) *
      (dpos c r (excerpt t r f) (A (late (t + r) f)) (B (late (t + r) f)) : ℝ)) =
      ((fun p : Film × Film => ψ p.2 * w (A p.2, B p.2) p.1) ∘ separate r) ∘ late t := by
    funext f
    simp only [Function.comp_apply, separate, w]
    rw [late_add]
    rfl
  rw [e]
  refine ⟨((late_mp hcρ t).integrable_comp hφ.aestronglyMeasurable).mpr
    (((split_film hcρ r).integrable_comp hm.aestronglyMeasurable).mpr hint), ?_⟩
  refine (mp_integral (late_mp hcρ t) hφ).trans ?_
  refine (mp_integral (split_film hcρ r) hm).trans ?_
  rw [wdep_integral hw hwi hwc hK hψ hb]
  simp only [w, dpos_mean hcρ h1 c, mul_zero, integral_zero]

end Means

/-! ### Pathwise, along the paired chain -/

section Path

open Classical

variable (r : Time) (A : ℝ) (s₀ : PState) (W : ℕ → Film) (c : ℕ → Bool)

/-- The excess at step i of the chain, at the site x, for heights h at the cuts. -/
def exS (h : ℕ → ℤ → ℝ) (i : ℕ) (x : ℤ) : ℝ :=
  h i x - h (i + 1) (tsel (c i) r (W i) x) - fr r (W i) x

/-- Once stopped, the chain stays. -/
lemma pchain_frozen {j : ℕ} (hj : pchain r A s₀ W c j ∈ frozen r A) :
    ∀ k, pchain r A s₀ W c (j + k) = pchain r A s₀ W c j
  | 0 => rfl
  | k + 1 => by
    rw [← add_assoc, pchain_succ, pchain_frozen hj k]
    simp only [pstep, hj, ↓reduceIte]

/-- Telescoping of the heights along both paths while active. -/
lemma ptele (h : ℕ → ℤ → ℝ) (h0 : s₀.2.2 = 0) : ∀ m : ℕ,
    (∀ i < m, pchain r A s₀ W c i ∉ frozen r A) →
    (h 0 s₀.2.1 - h 0 s₀.1) - (pchain r A s₀ W c m).2.2 -
        (h m (pchain r A s₀ W c m).2.1 - h m (pchain r A s₀ W c m).1) =
      ∑ i ∈ range m, (exS r W c h i (pchain r A s₀ W c i).2.1 -
        exS r W c h i (pchain r A s₀ W c i).1)
  | 0, _ => by simp [pchain, h0]
  | m + 1, hm => by
    have ih := ptele h h0 m fun i hi => hm i (Nat.lt_succ_of_lt hi)
    have hnf := hm m (Nat.lt_succ_self m)
    rw [sum_range_succ, ← ih, pchain_succ]
    simp only [pstep, hnf, ↓reduceIte, pmove, exS]
    ring

/-- The stopping step τ ∧ n. -/
def cutJ (n : ℕ) : ℕ :=
  Nat.find (⟨n, Or.inl rfl⟩ : ∃ j, j = n ∨ pchain r A s₀ W c j ∈ frozen r A)

/-- The event τ ∧ n = j, read on the states up to j. -/
def evX (n j : ℕ) : Prop :=
  (∀ i < j, pchain r A s₀ W c i ∉ frozen r A) ∧ (j = n ∨ pchain r A s₀ W c j ∈ frozen r A)

lemma cutJ_le_of {n j : ℕ} (h : j = n ∨ pchain r A s₀ W c j ∈ frozen r A) :
    cutJ r A s₀ W c n ≤ j := by
  unfold cutJ
  exact Nat.find_min' _ h

lemma cutJ_le (n : ℕ) : cutJ r A s₀ W c n ≤ n := cutJ_le_of r A s₀ W c (Or.inl rfl)

lemma cutJ_spec (n : ℕ) :
    cutJ r A s₀ W c n = n ∨ pchain r A s₀ W c (cutJ r A s₀ W c n) ∈ frozen r A := by
  unfold cutJ
  exact Nat.find_spec (⟨n, Or.inl rfl⟩ : ∃ j, j = n ∨ pchain r A s₀ W c j ∈ frozen r A)

lemma cutJ_min (n : ℕ) : ∀ i < cutJ r A s₀ W c n, pchain r A s₀ W c i ∉ frozen r A := by
  intro i hi hf
  unfold cutJ at hi
  exact Nat.find_min (⟨n, Or.inl rfl⟩ : ∃ j, j = n ∨ pchain r A s₀ W c j ∈ frozen r A) hi
    (Or.inr hf)

lemma pchain_cutJ (n : ℕ) : pchain r A s₀ W c n = pchain r A s₀ W c (cutJ r A s₀ W c n) := by
  rcases cutJ_spec r A s₀ W c n with h | h
  · rw [h]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (cutJ_le r A s₀ W c n)
    conv_lhs => rw [hk]
    exact pchain_frozen r A s₀ W c h k

lemma ev_iff {n j : ℕ} (hj : j ≤ n) : evX r A s₀ W c n j ↔ j = cutJ r A s₀ W c n := by
  constructor
  · rintro ⟨hlt, hP⟩
    refine le_antisymm ?_ (cutJ_le_of r A s₀ W c hP)
    by_contra hc
    rw [not_le] at hc
    rcases cutJ_spec r A s₀ W c n with h | h
    · omega
    · exact hlt _ hc h
  · rintro rfl
    exact ⟨cutJ_min r A s₀ W c n, cutJ_spec r A s₀ W c n⟩

/-- Exactly one cut j ≤ n is the stopping step. -/
lemma sum_ev (n : ℕ) (g : ℕ → PState → ℝ) :
    ∑ j ∈ range (n + 1), (if evX r A s₀ W c n j then g j (pchain r A s₀ W c j) else 0) =
      g (cutJ r A s₀ W c n) (pchain r A s₀ W c (cutJ r A s₀ W c n)) := by
  have e : ∀ j ∈ range (n + 1),
      (if evX r A s₀ W c n j then g j (pchain r A s₀ W c j) else 0) =
        if j = cutJ r A s₀ W c n then g j (pchain r A s₀ W c j) else 0 := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    by_cases h : j = cutJ r A s₀ W c n
    · have hh := (ev_iff r A s₀ W c hjn).2 h
      simp only [hh, ↓reduceIte]
      simp only [h, ↓reduceIte]
    · have h' : ¬ evX r A s₀ W c n j := fun hh => h ((ev_iff r A s₀ W c hjn).1 hh)
      simp only [h', h, ↓reduceIte]
  rw [sum_congr rfl e, sum_ite_eq' (range (n + 1)) (cutJ r A s₀ W c n)]
  have hmem : cutJ r A s₀ W c n ∈ range (n + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le (cutJ_le r A s₀ W c n))
  simp only [hmem, ↓reduceIte]

/-- The pathwise bound: |D_n| is at most the top difference, the difference at the stopping cut,
and the excesses of both paths. -/
theorem path_bound (h : ℕ → ℤ → ℝ) (h0 : s₀.2.2 = 0) (n : ℕ)
    (hex : ∀ i < n, 0 ≤ exS r W c h i (pchain r A s₀ W c i).1 ∧
      0 ≤ exS r W c h i (pchain r A s₀ W c i).2.1) :
    |(pchain r A s₀ W c n).2.2| ≤ |h 0 s₀.2.1 - h 0 s₀.1| +
      ∑ j ∈ range (n + 1), (if evX r A s₀ W c n j then
        |h j (pchain r A s₀ W c j).2.1 - h j (pchain r A s₀ W c j).1| else 0) +
      ∑ i ∈ range n, (exS r W c h i (pchain r A s₀ W c i).2.1 +
        exS r W c h i (pchain r A s₀ W c i).1) := by
  set J := cutJ r A s₀ W c n with hJ
  have hJn : J ≤ n := cutJ_le r A s₀ W c n
  have hT := ptele r A s₀ W c h h0 J (cutJ_min r A s₀ W c n)
  rw [sum_ev r A s₀ W c n (fun j s => |h j s.2.1 - h j s.1|), pchain_cutJ r A s₀ W c n]
  set S := ∑ i ∈ range J, (exS r W c h i (pchain r A s₀ W c i).2.1 -
    exS r W c h i (pchain r A s₀ W c i).1)
  have hS : |S| ≤ ∑ i ∈ range n, (exS r W c h i (pchain r A s₀ W c i).2.1 +
      exS r W c h i (pchain r A s₀ W c i).1) := by
    calc |S| ≤ ∑ i ∈ range J, |exS r W c h i (pchain r A s₀ W c i).2.1 -
          exS r W c h i (pchain r A s₀ W c i).1| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ range J, (exS r W c h i (pchain r A s₀ W c i).2.1 +
          exS r W c h i (pchain r A s₀ W c i).1) := by
          refine sum_le_sum fun i hi => ?_
          have hin : i < n := lt_of_lt_of_le (mem_range.mp hi) hJn
          obtain ⟨ha, hb⟩ := hex i hin
          rw [abs_le]; constructor <;> linarith
      _ ≤ _ := by
          refine sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hJn) fun i hi _ => ?_
          obtain ⟨ha, hb⟩ := hex i (mem_range.mp hi)
          linarith
  have e : (pchain r A s₀ W c J).2.2 = (h 0 s₀.2.1 - h 0 s₀.1) -
      (h J (pchain r A s₀ W c J).2.1 - h J (pchain r A s₀ W c J).1) - S := by linarith
  rw [e]
  calc |(h 0 s₀.2.1 - h 0 s₀.1) - (h J (pchain r A s₀ W c J).2.1 -
        h J (pchain r A s₀ W c J).1) - S| ≤
      |(h 0 s₀.2.1 - h 0 s₀.1) - (h J (pchain r A s₀ W c J).2.1 -
        h J (pchain r A s₀ W c J).1)| + |S| := abs_sub_le_add _ _
    _ ≤ |h 0 s₀.2.1 - h 0 s₀.1| + |h J (pchain r A s₀ W c J).2.1 -
        h J (pchain r A s₀ W c J).1| + |S| := by gcongr; exact abs_sub_le_add _ _
    _ ≤ _ := by linarith

/-- The separation after one more step. -/
lemma pchain_gap (j : ℕ) :
    (((pchain r A s₀ W c (j + 1)).2.1 - (pchain r A s₀ W c (j + 1)).1 : ℤ) : ℝ) =
      (((pchain r A s₀ W c j).2.1 - (pchain r A s₀ W c j).1 : ℤ) : ℝ) +
        (if pchain r A s₀ W c j ∈ frozen r A then 0 else
          (dpos (c j) r (W j) (pchain r A s₀ W c j).1 (pchain r A s₀ W c j).2.1 : ℝ)) := by
  rw [pchain_succ]
  by_cases hf : pchain r A s₀ W c j ∈ frozen r A
  · simp only [pstep, hf, ↓reduceIte, add_zero]
  · simp only [pstep, hf, ↓reduceIte, pmove, dpos]
    push_cast
    ring

/-- The separation is the initial separation plus the active steps. -/
lemma pchain_gap_sum (n : ℕ) :
    (((pchain r A s₀ W c n).2.1 - (pchain r A s₀ W c n).1 : ℤ) : ℝ) =
      ((s₀.2.1 - s₀.1 : ℤ) : ℝ) + ∑ j ∈ range n,
        (if pchain r A s₀ W c j ∈ frozen r A then 0 else
          (dpos (c j) r (W j) (pchain r A s₀ W c j).1 (pchain r A s₀ W c j).2.1 : ℝ)) := by
  induction n with
  | zero => simp [pchain]
  | succ n ih => rw [pchain_gap, ih, sum_range_succ]; ring

/-- Order at the cuts: a ≤ b is kept when every window keeps it. -/
lemma pchain_order (n : ℕ)
    (hW : ∀ j < n, ∀ a b : ℤ, a ≤ b → tsel (c j) r (W j) a ≤ tsel (c j) r (W j) b)
    (h0 : s₀.1 ≤ s₀.2.1) : ∀ j ≤ n, (pchain r A s₀ W c j).1 ≤ (pchain r A s₀ W c j).2.1
  | 0, _ => h0
  | j + 1, hj => by
    have ih := pchain_order n hW h0 j (Nat.le_of_succ_le hj)
    rw [pchain_succ]
    by_cases hf : pchain r A s₀ W c j ∈ frozen r A
    · simp only [pstep, hf, ↓reduceIte]; exact ih
    · simp only [pstep, hf, ↓reduceIte, pmove]
      exact hW j (Nat.lt_of_succ_le hj) _ _ ih

end Path

end TetrominoDeposition.Cell.Edge
