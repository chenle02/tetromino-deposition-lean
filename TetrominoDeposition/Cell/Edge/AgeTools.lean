/-
Le Chen. The edge chord, module 9 (age), part 1: tools. A measurable flat winner of a window;
the profile f_s(y) on the film model and its translation invariance in law; a family on an
earlier film read at a site chosen by a later film; the exchange inequality at an intermediate
time. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.Edge.Mean

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace TetrominoDeposition.Cell.Edge

open Graphical
open Chord

/-! ### A measurable flat winner -/

section Winner

open Classical

/-- The winner rule: a flat winner into 0 if there is one, otherwise (0, 0); among admissible
pairs, the first in the enumeration. -/
def wP (l : Time) (G : Film) (k : ℕ) : Prop :=
  winP l G (pairOf k).1 (pairOf k).2 ∨ ((¬ ∃ x q, winP l G x q) ∧ pairOf k = (0, 0))

lemma wP_exists (l : Time) (G : Film) : ∃ k, wP l G k := by
  by_cases h : ∃ x q, winP l G x q
  · obtain ⟨x, q, h⟩ := h
    exact ⟨Encodable.encode (x, q), Or.inl (by rw [pairOf_encode]; exact h)⟩
  · exact ⟨Encodable.encode ((0 : ℤ), (0 : ℤ)), Or.inr ⟨h, pairOf_encode _⟩⟩

/-- The chosen flat winner (start, reward) of a window film. -/
def wsel (l : Time) (G : Film) : ℤ × ℤ := pairOf (Nat.find (wP_exists l G))

lemma wP_meas (l : Time) (k : ℕ) : MeasurableSet {G | wP l G k} := by
  refine measurableSet_setOfPred.mpr ?_
  unfold wP
  have hw : Measurable fun G => ∃ x q, winP l G x q :=
    Measurable.exists fun x => Measurable.exists fun q => winP_meas l x q
  exact (winP_meas _ _ _).or (hw.not.and measurable_const)

lemma wsel_meas (l : Time) : Measurable (wsel l) :=
  measurable_from_nat.comp (measurable_find (wP_exists l) (wP_meas l))

/-- The start of the chosen flat winner into 0 over a window of duration l at the front. -/
def Zw (l : Time) (G : Film) : ℤ := (wsel l (early l G)).1

/-- The weight of the chosen flat winner. -/
def Fw (l : Time) (G : Film) : ℝ := ((wsel l (early l G)).2 : ℝ)

lemma Zw_meas (l : Time) : Measurable (Zw l) :=
  measurable_fst.comp ((wsel_meas l).comp (early_meas l))

lemma Fw_meas (l : Time) : Measurable (Fw l) :=
  (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
    (measurable_snd.comp ((wsel_meas l).comp (early_meas l)))

variable {f : Film}

/-- On a ready film the chosen start carries a path into 0 of the chosen weight, and that
weight is the flat score. -/
lemma wsel_spec (hf : readyFilm f) (l : Time) :
    pr l (early l f) (Zw l f) (wsel l (early l f)).2 ∧
      Fw l f = lineScore (frames f) f.val.2 0 (initialWindow l) .output 0 := by
  obtain ⟨x, q, hw, hL⟩ := win_exists hf l
  have hs : winP l (early l f) (wsel l (early l f)).1 (wsel l (early l f)).2 := by
    rcases Nat.find_spec (wP_exists l (early l f)) with h | ⟨h, -⟩
    · exact h
    · exact absurd ⟨x, q, hw⟩ h
  refine ⟨hs.1, ?_⟩
  have h1 := hs.2 x q hw.1
  have h2 := hw.2 _ _ hs.1
  have he : (wsel l (early l f)).2 = q := le_antisymm h2 h1
  simp only [Fw, he]
  exact hL

end Winner

/-! ### The profile on the film model -/

section Profile

variable {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]

/-- The profile f_s(y) at age s, read on the film before s. -/
def prof (s : Time) (y : ℤ) (f : Film) : ℝ := pathTop s (early s f) y

lemma prof_meas (s : Time) (y : ℤ) : Measurable (prof s y) :=
  (pathTop_meas s y).comp (early_meas s)

lemma flat_film (f : Film) (t : Time) (y : ℤ) :
    flat frames flags t y f = lineScore (frames f) f.val.2 y (initialWindow t) .output 0 := by
  rw [flags_marks f]; rfl

lemma prof_flat {f : Film} (hf : readyFilm f) (s : Time) (y : ℤ) :
    prof s y f = flat frames flags s y f := by
  rw [prof, pathTop_early hf, flat_film]

lemma Fw_prof {f : Film} (hf : readyFilm f) (l : Time) : Fw l f = prof l 0 f := by
  rw [(wsel_spec hf l).2, prof, pathTop_early hf]

lemma prof_int (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ)) (s : Time) (y : ℤ) :
    Integrable (prof s y) ρ := by
  have h := (flat_int hcρ hα s y).add
    (integrable_const ((s:ℝ) * velocity ρ frames (marks ∘ flags) 0))
  refine h.congr ?_
  filter_upwards [film_ready hcρ] with f hf
  simp only [Pi.add_apply, sub_add_cancel]
  exact (prof_flat hf s y).symm

/-- Translation in law of the profile: the profile read from site k on has the law of the
profile read from 0 on. -/
lemma prof_shift (hcρ : MarkedClocks α ρ frames flags) (s : Time) (k : ℤ) {Φ : (ℤ → ℝ) → ℝ}
    (hΦ : Measurable Φ) :
    ∫ f, Φ (fun y => prof s (y + k) f) ∂ρ = ∫ f, Φ (fun y => prof s y f) ∂ρ := by
  have hm : Measurable fun f => Φ (fun y => prof s (y + k) f) :=
    hΦ.comp (Measurable.of_eval fun y => prof_meas s (y + k))
  calc ∫ f, Φ (fun y => prof s (y + k) f) ∂ρ
      = ∫ f, Φ (fun y => prof s (y + k) (roll k f)) ∂ρ := (mp_integral (roll_mp hcρ k) hm).symm
    _ = ∫ f, Φ (fun y => prof s y f) ∂ρ := by
      refine integral_congr_ae ?_
      filter_upwards [film_ready hcρ] with f hf
      congr 1
      funext y
      exact pathTop_roll_early hf s k y

/-- The mean of the profile is the same at every site. -/
lemma prof_mean (hcρ : MarkedClocks α ρ frames flags) (s : Time) (y : ℤ) :
    ∫ f, prof s y f ∂ρ = ∫ f, prof s 0 f ∂ρ := by
  have h := prof_shift hcρ s y (Φ := fun g => g 0) (measurable_pi_apply 0)
  simpa using h

lemma prof_abs_mean (hcρ : MarkedClocks α ρ frames flags) (s : Time) (y : ℤ) :
    ∫ f, |prof s y f| ∂ρ = ∫ f, |prof s 0 f| ∂ρ := by
  have h := prof_shift hcρ s y (Φ := fun g => |g 0|)
    (continuous_abs.measurable.comp (measurable_pi_apply 0))
  simpa using h

/-- The mean absolute difference of the profile depends only on the difference of the sites. -/
lemma prof_diff (hcρ : MarkedClocks α ρ frames flags) (s : Time) (x y : ℤ) :
    ∫ f, |prof s x f - prof s y f| ∂ρ = ∫ f, |prof s (x - y) f - prof s 0 f| ∂ρ := by
  have hΦ : Measurable fun g : ℤ → ℝ => |g (x - y) - g 0| := by fun_prop
  have h := prof_shift hcρ s y hΦ
  simpa using h

/-- The mean absolute difference is subadditive in the difference of the sites. -/
lemma prof_sub_add (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ)) (s : Time)
    (d e : ℤ) :
    ∫ f, |prof s (d + e) f - prof s 0 f| ∂ρ ≤
      ∫ f, |prof s d f - prof s 0 f| ∂ρ + ∫ f, |prof s e f - prof s 0 f| ∂ρ := by
  have i1 : Integrable (fun f => |prof s (d + e) f - prof s e f|) ρ :=
    ((prof_int hcρ hα s _).sub (prof_int hcρ hα s _)).abs
  have i2 : Integrable (fun f => |prof s e f - prof s 0 f|) ρ :=
    ((prof_int hcρ hα s _).sub (prof_int hcρ hα s _)).abs
  have h1 : ∫ f, |prof s (d + e) f - prof s 0 f| ∂ρ ≤
      ∫ f, (|prof s (d + e) f - prof s e f| + |prof s e f - prof s 0 f|) ∂ρ :=
    integral_mono (((prof_int hcρ hα s _).sub (prof_int hcρ hα s _)).abs) (i1.add i2)
      fun f => abs_sub_le _ _ _
  have h2 := prof_diff hcρ s (d + e) e
  rw [add_sub_cancel_right] at h2
  rw [integral_add i1 i2, h2] at h1
  exact h1

end Profile

/-! ### A family on the earlier film read at a site of the later film -/

section Product

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma dep_meas {u : ℤ → X → ℝ} (hu : ∀ z, Measurable (u z)) {K : Y → ℤ} (hK : Measurable K) :
    Measurable fun p : X × Y => u (K p.2) p.1 :=
  meas_dep (K := fun p : X × Y => K p.2) (F := fun z p => u z p.1) (hK.comp measurable_snd)
    fun z => (hu z).comp measurable_fst

/-- Integrability of u_{K(y)}(x) on the product, when the absolute means of the family are
bounded. -/
lemma dep_integrable {u : ℤ → X → ℝ} (hu : ∀ z, Measurable (u z))
    (hi : ∀ z, Integrable (u z) μ) {c : ℝ} (hc : ∀ z, ∫ x, |u z x| ∂μ ≤ c) {K : Y → ℤ}
    (hK : Measurable K) :
    Integrable (fun p : X × Y => u (K p.2) p.1) (μ.prod ν) := by
  rw [integrable_prod_iff' (dep_meas hu hK).aestronglyMeasurable]
  refine ⟨ae_of_all _ fun y => hi (K y), ?_⟩
  have hm2 : Measurable fun y => ∫ x, ‖u (K y) x‖ ∂μ :=
    meas_dep (K := K) (F := fun z _ => ∫ x, ‖u z x‖ ∂μ) hK fun z => measurable_const
  refine (integrable_const c).mono' hm2.aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun x => norm_nonneg _)]
  simpa only [Real.norm_eq_abs] using hc (K y)

/-- The mean of u_{K(y)}(x) on the product, when the means of the family are equal. -/
lemma dep_integral {u : ℤ → X → ℝ} (hu : ∀ z, Measurable (u z))
    (hi : ∀ z, Integrable (u z) μ) {c : ℝ} (hc : ∀ z, ∫ x, |u z x| ∂μ ≤ c) {K : Y → ℤ}
    (hK : Measurable K) {m : ℝ} (hm : ∀ z, ∫ x, u z x ∂μ = m) :
    ∫ p : X × Y, u (K p.2) p.1 ∂(μ.prod ν) = m := by
  rw [integral_prod_symm _ (dep_integrable hu hi hc hK)]
  simp only [hm, integral_const, probReal_univ, one_smul]

omit [IsProbabilityMeasure μ] in
/-- E(a − b)₊ = E|a − b| / 2 when a and b have the same mean. -/
lemma pos_part_half {a b : X → ℝ} (ha : Integrable a μ) (hb : Integrable b μ)
    (hab : ∫ x, a x ∂μ = ∫ x, b x ∂μ) :
    ∫ x, max (a x - b x) 0 ∂μ = (∫ x, |a x - b x| ∂μ) / 2 := by
  have e : (fun x => max (a x - b x) 0) = fun x => ((a x - b x) + |a x - b x|) / 2 := by
    funext x
    rcases le_total 0 (a x - b x) with h | h
    · rw [max_eq_left h, abs_of_nonneg h]; ring
    · rw [max_eq_right h, abs_of_nonpos h]; ring
  have i1 : Integrable (fun x => a x - b x) μ := ha.sub hb
  rw [e, integral_div, integral_add i1 i1.abs, integral_sub ha hb, hab, sub_self, zero_add]

end Product

/-! ### The exchange inequality at an intermediate time -/

section Exchange

/-- The two join events of E:power-edge-pair, from x and from 0. -/
def twoJoin (v0 C M : ℝ) (r : Time) (x : ℤ) : Set Film :=
  joinSet v0 C M r x ∩ joinSet v0 C M r 0

lemma twoJoin_meas (v0 C M : ℝ) (r : Time) (x : ℤ) : MeasurableSet (twoJoin v0 C M r x) :=
  (joinSet_meas _ _ _ _ _).inter (joinSet_meas _ _ _ _ _)

/-- pointwise: with h = f_s and the later film G = late s f, the output h'(0) = f_{s+r}(0)
dominates h(Z) + F for the flat winner (Z, F) of G, and dominates h(i) + r v0 − C M when i
joins the output; so, on both join events, (h(i) − h(Z))₊ ≤ h'(0) − h(Z) − F + (F − r v0)₊ + C
M for i = x, 0. -/
lemma age_point {s r : Time} {v0 C M : ℝ} (hCM : 0 ≤ C * M) {x : ℤ} {f : Film}
    (hf : readyFilm f) (hG : readyFilm (late s f)) :
    (twoJoin v0 C M r x).indicator 1 (late s f) *
        (max (prof s x f - prof s (Zw r (late s f)) f) 0 +
          max (prof s 0 f - prof s (Zw r (late s f)) f) 0) ≤
      2 * (prof (s + r) 0 f - prof s (Zw r (late s f)) f - Fw r (late s f)) +
        2 * max (Fw r (late s f) - r * v0) 0 + 2 * (C * M) := by
  set G := late s f with hGdef
  set Z := Zw r G
  set F := Fw r G
  set H := prof (s + r) 0 f
  have hspec := wsel_spec hG r
  have hZ : prof s Z f + F ≤ H := flat_join hf hspec.1
  have hF0 : 0 ≤ max (F - r * v0) 0 := le_max_right _ _
  have key : ∀ i, G ∈ joinSet v0 C M r i →
      max (prof s i f - prof s Z f) 0 ≤ (H - prof s Z f - F) + max (F - r * v0) 0 + C * M := by
    intro i hi
    obtain ⟨q, hq, hqv⟩ := hi
    have h1 : prof s i f + q ≤ H := flat_join hf hq
    have h2 := le_max_left (F - r * v0) 0
    refine max_le ?_ (by linarith)
    linarith
  by_cases hJ : G ∈ twoJoin v0 C M r x
  · rw [Set.indicator_of_mem hJ, Pi.one_apply, one_mul]
    have h1 := key x hJ.1
    have h2 := key 0 hJ.2
    linarith
  · rw [Set.indicator_of_notMem hJ, zero_mul]
    linarith

end Exchange

end TetrominoDeposition.Cell.Edge
