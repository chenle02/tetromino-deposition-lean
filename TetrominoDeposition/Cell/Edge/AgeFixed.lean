/-
Le Chen. The edge chord, module 9 (age), part 2: one fixed age. With h = f_s, the later film
after s, and the flat winner (Z, F) of its first r: (h(i) − h(Z))₊ ≤ h'(0) − h(Z) − F + (F − r
v0)₊ + C M_r on both join events of E:power-edge-pair; averaging first over the earlier film
gives E|h(x) − h(0)| ≤ 8 (m(s + r) − m(s) − m(r)) + (16 + 8C) M_r (`age_fixed`). Book, Chapter
14.
-/
module

public import TetrominoDeposition.Cell.Edge.AgeTools

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Cell.Edge

open Graphical
open Chord

/-! ### One age on the film model -/

section Film

variable {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]

/-- The left side of the exchange bound, as a function of (earlier film, later film). -/
def psiAge (J : Set Film) (s r : Time) (x : ℤ) (p : Film × Film) : ℝ :=
  J.indicator 1 p.2 * (max (pathTop s p.1 x - pathTop s p.1 (Zw r p.2)) 0 +
    max (pathTop s p.1 0 - pathTop s p.1 (Zw r p.2)) 0)

lemma psiAge_meas {J : Set Film} (hJ : MeasurableSet J) (s r : Time) (x : ℤ) :
    Measurable (psiAge J s r x) := by
  have hI : Measurable fun p : Film × Film => J.indicator (1 : Film → ℝ) p.2 :=
    (measurable_const.indicator hJ).comp measurable_snd
  refine meas_dep (K := fun p : Film × Film => Zw r p.2)
    (F := fun z p => J.indicator 1 p.2 * (max (pathTop s p.1 x - pathTop s p.1 z) 0 +
      max (pathTop s p.1 0 - pathTop s p.1 z) 0)) ((Zw_meas r).comp measurable_snd) fun z => ?_
  have h1 : Measurable fun p : Film × Film => pathTop s p.1 x :=
    (pathTop_meas s x).comp measurable_fst
  have h0 : Measurable fun p : Film × Film => pathTop s p.1 0 :=
    (pathTop_meas s 0).comp measurable_fst
  have hz : Measurable fun p : Film × Film => pathTop s p.1 z :=
    (pathTop_meas s z).comp measurable_fst
  exact hI.mul (((h1.sub hz).max measurable_const).add ((h0.sub hz).max measurable_const))

lemma pos_le_abs_add (a b : ℝ) : max (a - b) 0 ≤ |a| + |b| :=
  max_le (by linarith [le_abs_self a, neg_abs_le b]) (by positivity)

omit [IsProbabilityMeasure ρ] in
/-- Integrals over the law before s are integrals of the profile. -/
lemma past_integral (s : Time) {φ : Film → ℝ} (hφ : Measurable φ) :
    ∫ e, φ e ∂(pastLaw ρ s) = ∫ f, φ (early s f) ∂ρ :=
  (mp_integral (save_early ρ s) hφ).symm

lemma past_int (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ)) (s : Time) (z : ℤ) :
    Integrable (fun e => pathTop s e z) (pastLaw ρ s) :=
  ((save_early ρ s).integrable_comp (pathTop_meas s z).aestronglyMeasurable).mp
    (prof_int hcρ hα s z)

lemma past_abs (hcρ : MarkedClocks α ρ frames flags) (s : Time) (z : ℤ) :
    ∫ e, |pathTop s e z| ∂(pastLaw ρ s) ≤ ∫ f, |prof s 0 f| ∂ρ := by
  rw [past_integral s (φ := fun e => |pathTop s e z|)
    (continuous_abs.measurable.comp (pathTop_meas s z))]
  exact (prof_abs_mean hcρ s z).le

lemma past_mean (hcρ : MarkedClocks α ρ frames flags) (s : Time) (z : ℤ) :
    ∫ e, pathTop s e z ∂(pastLaw ρ s) = ∫ f, prof s 0 f ∂ρ := by
  rw [past_integral s (φ := fun e => pathTop s e z) (pathTop_meas s z)]
  exact prof_mean hcρ s z

lemma psiAge_int (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ)) {J : Set Film}
    (hJ : MeasurableSet J) (s r : Time) (x : ℤ) :
    Integrable (psiAge J s r x) ((pastLaw ρ s).prod ρ) := by
  have ix : Integrable (fun p : Film × Film => |pathTop s p.1 x|) ((pastLaw ρ s).prod ρ) :=
    ((past_int hcρ hα s x).comp_fst ρ).abs
  have i0 : Integrable (fun p : Film × Film => |pathTop s p.1 0|) ((pastLaw ρ s).prod ρ) :=
    ((past_int hcρ hα s 0).comp_fst ρ).abs
  have iz : Integrable (fun p : Film × Film => |pathTop s p.1 (Zw r p.2)|)
      ((pastLaw ρ s).prod ρ) :=
    (dep_integrable (u := fun z e => pathTop s e z) (fun z => pathTop_meas s z)
      (past_int hcρ hα s) (past_abs hcρ s) (Zw_meas r)).abs
  refine ((ix.add i0).add (iz.const_mul 2)).mono' (psiAge_meas hJ s r x).aestronglyMeasurable
    (ae_of_all _ fun p => ?_)
  have hI0 : 0 ≤ J.indicator (1 : Film → ℝ) p.2 := Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hI1 : J.indicator (1 : Film → ℝ) p.2 ≤ 1 := Set.indicator_le_self' (fun _ _ => zero_le_one) _
  have hS0 : 0 ≤ max (pathTop s p.1 x - pathTop s p.1 (Zw r p.2)) 0 +
      max (pathTop s p.1 0 - pathTop s p.1 (Zw r p.2)) 0 := by positivity
  have hS : max (pathTop s p.1 x - pathTop s p.1 (Zw r p.2)) 0 +
      max (pathTop s p.1 0 - pathTop s p.1 (Zw r p.2)) 0 ≤
      |pathTop s p.1 x| + |pathTop s p.1 0| + 2 * |pathTop s p.1 (Zw r p.2)| := by
    linarith [pos_le_abs_add (pathTop s p.1 x) (pathTop s p.1 (Zw r p.2)),
      pos_le_abs_add (pathTop s p.1 0) (pathTop s p.1 (Zw r p.2))]
  rw [Real.norm_eq_abs, psiAge, abs_of_nonneg (mul_nonneg hI0 hS0)]
  calc _ ≤ 1 * (max (pathTop s p.1 x - pathTop s p.1 (Zw r p.2)) 0 +
        max (pathTop s p.1 0 - pathTop s p.1 (Zw r p.2)) 0) :=
        mul_le_mul_of_nonneg_right hI1 hS0
    _ ≤ _ := by rw [one_mul]; exact hS

/-- The inner average over the earlier film: at least half the mean absolute difference. -/
lemma inner_lower (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ)) (s : Time)
    (x z : ℤ) :
    (∫ f, |prof s x f - prof s 0 f| ∂ρ) / 2 ≤
      ∫ e, (max (pathTop s e x - pathTop s e z) 0 + max (pathTop s e 0 - pathTop s e z) 0)
        ∂(pastLaw ρ s) := by
  set μ := pastLaw ρ s
  have ix := past_int hcρ hα s x
  have i0 := past_int hcρ hα s 0
  have iz := past_int hcρ hα s z
  have hx := pos_part_half ix iz (by rw [past_mean hcρ, past_mean hcρ])
  have h0 := pos_part_half i0 iz (by rw [past_mean hcρ, past_mean hcρ])
  have j1 : Integrable (fun e => |pathTop s e x - pathTop s e z|) μ := (ix.sub iz).abs
  have j2 : Integrable (fun e => |pathTop s e 0 - pathTop s e z|) μ := (i0.sub iz).abs
  have i1 : Integrable (fun e => max (pathTop s e x - pathTop s e z) 0) μ :=
    j1.mono' ((((pathTop_meas s x).sub (pathTop_meas s z)).max
      measurable_const).aestronglyMeasurable) (ae_of_all _ fun e => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact (max_le (le_abs_self _) (abs_nonneg _)))
  have i2 : Integrable (fun e => max (pathTop s e 0 - pathTop s e z) 0) μ :=
    j2.mono' ((((pathTop_meas s 0).sub (pathTop_meas s z)).max
      measurable_const).aestronglyMeasurable) (ae_of_all _ fun e => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact (max_le (le_abs_self _) (abs_nonneg _)))
  have hA : ∫ f, |prof s x f - prof s 0 f| ∂ρ = ∫ e, |pathTop s e x - pathTop s e 0| ∂μ :=
    (past_integral s (continuous_abs.measurable.comp
      ((pathTop_meas s x).sub (pathTop_meas s 0)))).symm
  have htri : ∫ e, |pathTop s e x - pathTop s e 0| ∂μ ≤
      ∫ e, |pathTop s e x - pathTop s e z| ∂μ + ∫ e, |pathTop s e 0 - pathTop s e z| ∂μ := by
    rw [← integral_add j1 j2]
    refine integral_mono (ix.sub i0).abs (j1.add j2) fun e => ?_
    have := abs_sub_le (pathTop s e x) (pathTop s e z) (pathTop s e 0)
    rw [abs_sub_comm (pathTop s e z) (pathTop s e 0)] at this
    exact this
  rw [integral_add i1 i2, hx, h0, hA]
  linarith

/-- the lower side: averaging first over the earlier film gives at least half the mean absolute
difference on the join event, of mass at least one half. -/
lemma age_lower (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ)) (s r : Time)
    {v0 C M : ℝ} {x : ℤ} (hJ : 1 / 2 ≤ ρ.real (twoJoin v0 C M r x)) :
    (∫ f, |prof s x f - prof s 0 f| ∂ρ) / 4 ≤
      ∫ f, psiAge (twoJoin v0 C M r x) s r x (separate s f) ∂ρ := by
  set J := twoJoin v0 C M r x
  have hJm : MeasurableSet J := twoJoin_meas v0 C M r x
  set A := ∫ f, |prof s x f - prof s 0 f| ∂ρ
  have hA0 : 0 ≤ A := integral_nonneg fun f => abs_nonneg _
  have hi := psiAge_int hcρ hα hJm s r x
  rw [mp_integral (split_film hcρ s) (psiAge_meas hJm s r x), integral_prod_symm _ hi]
  have hpt : ∀ G, J.indicator (1 : Film → ℝ) G * (A / 2) ≤
      ∫ e, psiAge J s r x (e, G) ∂(pastLaw ρ s) := by
    intro G
    simp only [psiAge]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (inner_lower hcρ hα s x (Zw r G))
      (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  have hind : Integrable (fun G => J.indicator (1 : Film → ℝ) G * (A / 2)) ρ :=
    ((integrable_const 1).indicator hJm).mul_const _
  have h1 := integral_mono hind hi.integral_prod_right hpt
  rw [integral_mul_const, integral_indicator_one hJm] at h1
  have : A / 4 ≤ ρ.real J * (A / 2) := by nlinarith
  linarith

/-- The excess (f_r(0) − r v0)₊ has mean at most 2 M_r. -/
lemma excess_le (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ)) {r : Time}
    (hr1 : 1 ≤ (r:ℝ)) {T : ℝ} (hrT : (r:ℝ) ≤ T) :
    ∫ f, max (prof r 0 f - r * velocity ρ frames (marks ∘ flags) 0) 0 ∂ρ ≤
      2 * Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r := by
  set v0 := velocity ρ frames (marks ∘ flags) 0
  set M := Mr ρ frames flags v0 T r
  have hM : 0 < M := Mr_pos (by linarith)
  set W := fun f => max (prof r 0 f - r * v0) 0
  have hXm : ∫ f, |Xr frames flags v0 r f| ^ pe ∂ρ ≤ M ^ pe := by
    have h := moment_le_of_pnorm_le (pnorm_le_Mr hcρ hα hr1 hrT).1
    rwa [Real.toNNReal_coe] at h
  have hXi := Xr_pow_int hcρ hα r
  have hb : Integrable (fun f => |prof r 0 f - r * v0|) ρ :=
    ((prof_int hcρ hα r 0).sub (integrable_const _)).abs
  have hWi : Integrable W ρ :=
    hb.mono'
      (((prof_meas r 0).sub_const _).max measurable_const).aestronglyMeasurable
      (ae_of_all _ fun f => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (le_abs_self _) (abs_nonneg _))
  have hbd : Integrable (fun f => M + |Xr frames flags v0 r f| ^ pe / M ^ 79) ρ :=
    (integrable_const M).add (hXi.div_const _)
  have hpt : ∀ᵐ f ∂ρ, W f ≤ M + |Xr frames flags v0 r f| ^ pe / M ^ 79 := by
    filter_upwards [film_ready hcρ] with f hf
    have hW0 : 0 ≤ W f := le_max_right _ _
    have hWX : W f ≤ Xr frames flags v0 r f := by
      simp only [W]
      rw [prof_flat hf]
      exact Finset.le_sup' (fun y => max (flat frames flags r y f - r * v0) 0) (zero_mem_sites r)
    have h1 := le_add_pow hW0 hM
    have h2 : |W f| ^ pe ≤ |Xr frames flags v0 r f| ^ pe := by
      rw [abs_of_nonneg hW0, abs_of_nonneg (hW0.trans hWX)]
      exact pow_le_pow_left₀ hW0 hWX pe
    have h3 : |W f| ^ pe / M ^ 79 ≤ |Xr frames flags v0 r f| ^ pe / M ^ 79 :=
      div_le_div_of_nonneg_right h2 (by positivity)
    linarith
  have h := integral_mono_ae hWi hbd hpt
  rw [integral_add (integrable_const M) (hXi.div_const _), integral_const, integral_div,
    probReal_univ, one_smul] at h
  have e : M ^ pe / M ^ 79 = M := by
    rw [show pe = 79 + 1 from rfl, pow_succ]; field_simp
  have h4 : (∫ f, |Xr frames flags v0 r f| ^ pe ∂ρ) / M ^ 79 ≤ M ^ pe / M ^ 79 :=
    div_le_div_of_nonneg_right hXm (by positivity)
  linarith

/-- The right side of the exchange bound, as a function of the film. -/
def rhsAge (v0 C M : ℝ) (s r : Time) (f : Film) : ℝ :=
  2 * (prof (s + r) 0 f - prof s (Zw r (late s f)) f - Fw r (late s f)) +
    2 * max (Fw r (late s f) - r * v0) 0 + 2 * (C * M)

lemma Fw_int (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ)) (r : Time) :
    Integrable (Fw r) ρ := by
  refine (prof_int hcρ hα r 0).congr ?_
  filter_upwards [film_ready hcρ] with f hf
  exact (Fw_prof hf r).symm

/-- the upper side: the mean of h'(0) − h(Z) − F is m(s + r) − m(s) − m(r), since Z is read after
s and the profile has the same mean at every site. -/
lemma age_upper (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ)) (s r : Time)
    {v0 C M : ℝ} (hCM : 0 ≤ C * M) (x : ℤ) :
    ∫ f, psiAge (twoJoin v0 C M r x) s r x (separate s f) ∂ρ ≤
      2 * (∫ f, prof (s + r) 0 f ∂ρ - ∫ f, prof s 0 f ∂ρ - ∫ f, prof r 0 f ∂ρ) +
        2 * ∫ f, max (prof r 0 f - r * v0) 0 ∂ρ + 2 * (C * M) := by
  set J := twoJoin v0 C M r x
  have hJm : MeasurableSet J := twoJoin_meas v0 C M r x
  have hlate : ∀ᵐ f ∂ρ, readyFilm (late s f) :=
    (late_mp hcρ s).quasiMeasurePreserving.ae (film_ready hcρ)
  have hpt : ∀ᵐ f ∂ρ, psiAge J s r x (separate s f) ≤ rhsAge v0 C M s r f := by
    filter_upwards [film_ready hcρ, hlate] with f hf hG
    exact age_point hCM hf hG
  -- integrability
  have hL : Integrable (fun f => psiAge J s r x (separate s f)) ρ :=
    ((split_film hcρ s).integrable_comp (psiAge_meas hJm s r x).aestronglyMeasurable).mpr
      (psiAge_int hcρ hα hJm s r x)
  have hZm := dep_meas (Y := Film) (u := fun z e => pathTop s e z)
    (fun z => pathTop_meas s z) (Zw_meas r)
  have hZp := dep_integrable (μ := pastLaw ρ s) (ν := ρ) (u := fun z e => pathTop s e z)
    (fun z => pathTop_meas s z) (past_int hcρ hα s) (past_abs hcρ s) (Zw_meas r)
  have iZ : Integrable (fun f => prof s (Zw r (late s f)) f) ρ :=
    ((split_film hcρ s).integrable_comp hZm.aestronglyMeasurable).mpr hZp
  have eZ : ∫ f, prof s (Zw r (late s f)) f ∂ρ = ∫ f, prof s 0 f ∂ρ := by
    have h := mp_integral (split_film hcρ s) hZm
    rw [dep_integral (fun z => pathTop_meas s z) (past_int hcρ hα s) (past_abs hcρ s)
      (Zw_meas r) (past_mean hcρ s)] at h
    exact h
  have iF : Integrable (fun f => Fw r (late s f)) ρ :=
    ((late_mp hcρ s).integrable_comp (Fw_meas r).aestronglyMeasurable).mpr (Fw_int hcρ hα r)
  have eF : ∫ f, Fw r (late s f) ∂ρ = ∫ f, prof r 0 f ∂ρ := by
    rw [mp_integral (late_mp hcρ s) (Fw_meas r)]
    refine integral_congr_ae ?_
    filter_upwards [film_ready hcρ] with f hf
    exact Fw_prof hf r
  have hPm : Measurable fun G => max (Fw r G - r * v0) 0 :=
    ((Fw_meas r).sub_const _).max measurable_const
  have iP : Integrable (fun f => max (Fw r (late s f) - r * v0) 0) ρ := by
    have hb : Integrable (fun f => |Fw r (late s f) - r * v0|) ρ :=
      (iF.sub (integrable_const _)).abs
    refine hb.mono' (hPm.comp (late_meas s)).aestronglyMeasurable
      (ae_of_all _ fun f => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have eP : ∫ f, max (Fw r (late s f) - r * v0) 0 ∂ρ = ∫ f, max (prof r 0 f - r * v0) 0 ∂ρ := by
    rw [mp_integral (late_mp hcρ s) hPm]
    refine integral_congr_ae ?_
    filter_upwards [film_ready hcρ] with f hf
    simp only [Fw_prof hf r]
  have iH := prof_int hcρ hα (s + r) 0
  have iHZ : Integrable (fun f => prof (s + r) 0 f - prof s (Zw r (late s f)) f) ρ := iH.sub iZ
  have i1 : Integrable (fun f => prof (s + r) 0 f - prof s (Zw r (late s f)) f -
      Fw r (late s f)) ρ := iHZ.sub iF
  have i2 : Integrable (fun f => 2 * (prof (s + r) 0 f - prof s (Zw r (late s f)) f -
      Fw r (late s f)) + 2 * max (Fw r (late s f) - r * v0) 0) ρ :=
    (i1.const_mul 2).add (iP.const_mul 2)
  have iR : Integrable (rhsAge v0 C M s r) ρ := i2.add (integrable_const _)
  have h := integral_mono_ae hL iR hpt
  have eR : ∫ f, rhsAge v0 C M s r f ∂ρ =
      2 * (∫ f, prof (s + r) 0 f ∂ρ - ∫ f, prof s (Zw r (late s f)) f ∂ρ -
        ∫ f, Fw r (late s f) ∂ρ) + 2 * ∫ f, max (Fw r (late s f) - r * v0) 0 ∂ρ +
        2 * (C * M) := by
    simp only [rhsAge]
    rw [integral_add i2 (integrable_const _), integral_add (i1.const_mul 2) (iP.const_mul 2),
      integral_const_mul, integral_const_mul, integral_sub iHZ iF, integral_sub iH iZ,
      integral_const, probReal_univ, one_smul]
  rw [eR, eZ, eF, eP] at h
  exact h

/-- One age: if both joins hold with probability at least one half, then E|f_s(x) − f_s(0)| ≤ 8
(m(s + r) − m(s) − m(r)) + 16 M_r + 8 C M_r. -/
theorem age_fixed (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ)) (s : Time) {r : Time}
    (hr1 : 1 ≤ (r:ℝ)) {T : ℝ} (hrT : (r:ℝ) ≤ T) {C : ℝ} (hC : 0 ≤ C) {x : ℤ}
    (hJ : 1 / 2 ≤ ρ.real (twoJoin (velocity ρ frames (marks ∘ flags) 0) C
      (Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r) r x)) :
    ∫ f, |prof s x f - prof s 0 f| ∂ρ ≤
      8 * (∫ f, prof (s + r) 0 f ∂ρ - ∫ f, prof s 0 f ∂ρ - ∫ f, prof r 0 f ∂ρ) +
        (16 + 8 * C) * Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r := by
  set v0 := velocity ρ frames (marks ∘ flags) 0
  set M := Mr ρ frames flags v0 T r
  have hM : 0 < M := Mr_pos (by linarith)
  have h1 := age_lower hcρ hα s r hJ
  have h2 := age_upper hcρ hα s r (v0 := v0) (mul_nonneg hC hM.le) x
  have h3 := excess_le hcρ hα hr1 hrT
  linarith

end Film

end TetrominoDeposition.Cell.Edge
