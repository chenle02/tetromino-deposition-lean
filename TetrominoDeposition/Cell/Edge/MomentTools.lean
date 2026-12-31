/-
Le Chen. The edge chord, module 12 (moments), part 1: tools (Book, Chapter 14). Internal
helpers only; the statements of module 12 come later.

(a) The upper cut (`flat_split_le`): the flat score over [0, s + t] at y is at most the flat
score over [0, s] at a cut point z plus the flat score of the later film over [s, s + t] at y,
and z is reachable from y over [s, s + t]. From `cut_max`.
(b) The two-sided reach (`reach_two`, `reach_abs`) from `reach_interval`, with the Poisson tail
of each outward reach (`reach_tail`) and a union bound over a finite set of outputs
(`reachBad`, `reachBad_le`).
(c) Translation in law of a box maximum of the profile (`boxMax`, `boxMax_shift`,
`boxMax_shift_set`), and X_t as a box maximum on ready films (`Xr_box`).
(d) Fresh clocks restricted to an earlier event (`slice_restrict`, `film_restrict`):
ρ(E ∩ fail) ≤ η ρ(E), the book's conditional probability.
(e) A polynomial 160th moment (`flat_high`, `Xr_high`) from E:power-score-mgf at
θ = 1/(2D(1 + t)) and the bias bound.
(f) Translation of the flat reward in law under pastLaw (`fr_shift`, `fr_shift_pt`).
-/
module

public import TetrominoDeposition.Cell.Edge.HalfPlane

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal Nat

namespace TetrominoDeposition.Cell.Edge

open Graphical Chord

/-! ### (a) The upper cut and (b) the reach -/

section Cut

variable {f : Film}

/-- (a) The upper cut: f_{s+t}(y) ≤ f_s(z) + (flat score of the later film at y), with z
reachable from y over [s, s + t]. -/
theorem flat_split_le (hf : readyFilm f) (s t : Time) (y : ℤ) :
    ∃ z : ℤ, passage (frames f) f.val.2 s (s + t) z y ≠ ⊥ ∧
      pathTop (s + t) (early (s + t) f) y ≤
        pathTop s (early s f) z + pathTop t (excerpt s t f) y := by
  obtain ⟨x, v, hv, hL⟩ := flat_attain hf (s + t) y
  have hc := cut_max (n := frames f) (b := f.val.2) (x := x) (y := y) hf.1
    (zero_le (a := s)) (le_self_add : s ≤ s + t)
  obtain ⟨z, hz⟩ := hc.1
  simp only at hz
  rw [hv] at hz
  have h1 : passage (frames f) f.val.2 0 s x z ≠ ⊥ := fun h => by
    rw [h, WithBot.bot_add] at hz; exact WithBot.bot_ne_coe hz
  have h2 : passage (frames f) f.val.2 s (s + t) z y ≠ ⊥ := fun h => by
    rw [h, WithBot.add_bot] at hz; exact WithBot.bot_ne_coe hz
  obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp h1
  obtain ⟨c, hc'⟩ := WithBot.ne_bot_iff_exists.mp h2
  have hac : a + c = v := by
    rw [← ha, ← hc', ← WithBot.coe_add] at hz
    exact WithBot.coe_inj.mp hz
  refine ⟨z, h2, ?_⟩
  have t1 := passage_le_top hf ha.symm
  have t2 := reward_le_pathTop hf hc'.symm
  rw [hL]
  have e : ((a + c : ℤ) : ℝ) = v := by rw [hac]
  push_cast at e
  linarith

/-- (b) A site with a path into y over [s, s + t] lies within the two outward reaches of y. -/
lemma reach_two (hf : readyFilm f) {s t : Time} {z y : ℤ}
    (h : passage (frames f) f.val.2 s (s + t) z y ≠ ⊥) :
    y - outward false (frames f) (flags f) s (s + t) y ≤ z ∧
      z ≤ y + outward true (frames f) (flags f) s (s + t) y := by
  have h' : canReach (frames f) (flags f) s (s + t) z y := by
    show passage (frames f) (marks (flags f)) s (s + t) z y ≠ ⊥
    rw [← flags_marks f]; exact h
  exact (reach_interval hf.1 le_self_add).mp h'

/-- (b) The distance to a reachable site is at most any common bound of the two reaches. -/
lemma reach_abs (hf : readyFilm f) {s t : Time} {z y : ℤ}
    (h : passage (frames f) f.val.2 s (s + t) z y ≠ ⊥) {K : ℝ}
    (hK1 : (outward false (frames f) (flags f) s (s + t) y : ℝ) ≤ K)
    (hK2 : (outward true (frames f) (flags f) s (s + t) y : ℝ) ≤ K) :
    |(z : ℝ) - y| ≤ K := by
  obtain ⟨h3, h4⟩ := reach_two hf h
  have h3' : (y : ℝ) - (outward false (frames f) (flags f) s (s + t) y : ℝ) ≤ z := by
    exact_mod_cast h3
  have h4' : (z : ℝ) ≤ y + (outward true (frames f) (flags f) s (s + t) y : ℝ) := by
    exact_mod_cast h4
  rw [abs_le]; constructor <;> linarith

end Cut

section Reach

variable {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]

/-- (b) The Poisson tail of one outward reach over [s, s + t]. -/
lemma reach_tail (hcρ : MarkedClocks α ρ frames flags) (s t : Time) (y : ℤ) (right : Bool)
    (h1 : 1 ≤ (α:ℝ) * t) (x : ℝ) :
    ρ.real {f | (α:ℝ) * t + x ≤ (outward right (frames f) (flags f) s (s + t) y : ℝ)} ≤
      Real.exp 1 * Real.exp (-x / Real.sqrt ((α:ℝ) * t)) := by
  have hl := outward_law hcρ (le_self_add : s ≤ s + t) y right
  have hr : ((fraction α * ((s + t) - s) : ℝ≥0) : ℝ) = (α:ℝ) * t := by
    rw [add_tsub_cancel_left, NNReal.coe_mul]; rfl
  have h := poisson_tail hl (by rw [hr]; exact h1) x
  rw [hr] at h
  exact h

/-- (b) The films on which some output of Y has an outward reach over [s, s + t] at least K. -/
def reachBad (s t : Time) (Y : Finset ℤ) (K : ℝ) : Set Film :=
  ⋃ y ∈ Y, ({f | K ≤ (outward true (frames f) (flags f) s (s + t) y : ℝ)} ∪
    {f | K ≤ (outward false (frames f) (flags f) s (s + t) y : ℝ)})

lemma not_reachBad {s t : Time} {Y : Finset ℤ} {K : ℝ} {f : Film} (h : f ∉ reachBad s t Y K)
    {y : ℤ} (hy : y ∈ Y) :
    (outward true (frames f) (flags f) s (s + t) y : ℝ) < K ∧
      (outward false (frames f) (flags f) s (s + t) y : ℝ) < K := by
  simp only [reachBad, Set.mem_iUnion, Set.mem_union, not_exists, not_or] at h
  obtain ⟨h1, h2⟩ := h y hy
  have h1' : ¬ K ≤ (outward true (frames f) (flags f) s (s + t) y : ℝ) := h1
  have h2' : ¬ K ≤ (outward false (frames f) (flags f) s (s + t) y : ℝ) := h2
  rw [not_le] at h1' h2'
  exact ⟨h1', h2'⟩

/-- (b) The union bound for the reaches. -/
lemma reachBad_le (hcρ : MarkedClocks α ρ frames flags) (s t : Time) (Y : Finset ℤ)
    (h1 : 1 ≤ (α:ℝ) * t) (x : ℝ) :
    ρ.real (reachBad s t Y ((α:ℝ) * t + x)) ≤
      2 * Y.card * (Real.exp 1 * Real.exp (-x / Real.sqrt ((α:ℝ) * t))) := by
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  have hy : ∀ y ∈ Y, ρ.real
      ({f | (α:ℝ) * t + x ≤ (outward true (frames f) (flags f) s (s + t) y : ℝ)} ∪
        {f | (α:ℝ) * t + x ≤ (outward false (frames f) (flags f) s (s + t) y : ℝ)}) ≤
      2 * (Real.exp 1 * Real.exp (-x / Real.sqrt ((α:ℝ) * t))) := fun y _ => by
    refine (measureReal_union_le _ _).trans ?_
    have a1 := reach_tail hcρ s t y true h1 x
    have a2 := reach_tail hcρ s t y false h1 x
    linarith
  refine (sum_le_sum hy).trans ?_
  rw [sum_const, nsmul_eq_mul]
  linarith

end Reach

/-! ### (c) Translation in law of a box maximum -/

section Box

variable {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]

lemma box_nonempty' (n : ℕ) : (Icc (-(n:ℤ)) n).Nonempty := ⟨0, by simp⟩

/-- The positive excess of a profile g above s v, maximized over |x| ≤ n. -/
def boxF (s : Time) (v : ℝ) (n : ℕ) (g : ℤ → ℝ) : ℝ :=
  (Icc (-(n:ℤ)) n).sup' (box_nonempty' n) fun x => max (g x - s * v) 0

/-- The positive excess of the profile at time s above s v, maximized over |x − c| ≤ n. -/
def boxMax (s : Time) (v : ℝ) (n : ℕ) (c : ℤ) (f : Film) : ℝ :=
  boxF s v n (fun y => prof s (y + c) f)

lemma boxF_meas (s : Time) (v : ℝ) (n : ℕ) : Measurable (boxF s v n) := by
  have h := Finset.measurable_sup' (δ := ℤ → ℝ) (box_nonempty' n)
    (f := fun x (g : ℤ → ℝ) => max (g x - s * v) 0)
    (fun x _ => ((measurable_pi_apply x).sub_const _).max measurable_const)
  convert h using 1
  funext g
  simp only [boxF, Finset.sup'_apply]

lemma boxMax_meas (s : Time) (v : ℝ) (n : ℕ) (c : ℤ) : Measurable (boxMax s v n c) := by
  have h := (boxF_meas s v n).comp (Measurable.of_eval fun y => prof_meas s (y + c))
  exact h

lemma boxMax_nonneg (s : Time) (v : ℝ) (n : ℕ) (c : ℤ) (f : Film) : 0 ≤ boxMax s v n c f :=
  le_trans (le_max_right _ _) (Finset.le_sup' (fun x => max (prof s (x + c) f - s * v) 0)
    (show (0:ℤ) ∈ Icc (-(n:ℤ)) n by simp))

/-- (c) The box maximum at centre c has the law of the box maximum at centre 0. -/
lemma boxMax_shift (hcρ : MarkedClocks α ρ frames flags) (s : Time) (v : ℝ) (n : ℕ) (c : ℤ)
    {Φ : ℝ → ℝ} (hΦ : Measurable Φ) :
    ∫ f, Φ (boxMax s v n c f) ∂ρ = ∫ f, Φ (boxMax s v n 0 f) ∂ρ := by
  have h := prof_shift hcρ s c (hΦ.comp (boxF_meas s v n))
  have e0 : ∀ f, boxMax s v n 0 f = boxF s v n (fun y => prof s y f) := fun f => by
    simp only [boxMax, add_zero]
  simp only [e0]
  exact h

/-- (c) The same for the tail of the box maximum. -/
lemma boxMax_shift_set (hcρ : MarkedClocks α ρ frames flags) (s : Time) (v : ℝ) (n : ℕ)
    (c : ℤ) (a : ℝ) :
    ρ.real {f | a ≤ boxMax s v n c f} = ρ.real {f | a ≤ boxMax s v n 0 f} := by
  have hΦ : Measurable ((Set.Ici a).indicator (1 : ℝ → ℝ)) :=
    measurable_const.indicator measurableSet_Ici
  have h := boxMax_shift hcρ s v n c hΦ
  have e : ∀ c' : ℤ, ∫ f, (Set.Ici a).indicator (1 : ℝ → ℝ) (boxMax s v n c' f) ∂ρ =
      ρ.real {f | a ≤ boxMax s v n c' f} := fun c' => by
    have hS : MeasurableSet {f | a ≤ boxMax s v n c' f} :=
      measurableSet_le measurable_const (boxMax_meas s v n c')
    rw [← integral_indicator_one hS]
    rfl
  rw [← e c, ← e 0]
  exact h

/-- (c) On a ready film X_t is the box maximum at centre 0 of radius ⌊t⌋. -/
lemma Xr_box {f : Film} (hf : readyFilm f) (v : ℝ) (t : Time) :
    Xr frames flags v t f = boxMax t v ⌊(t:ℝ)⌋₊ 0 f := by
  unfold Xr boxMax boxF sites
  refine Finset.sup'_congr _ rfl fun y _ => ?_
  show max (flat frames flags t y f - t * v) 0 = max (prof t (y + 0) f - t * v) 0
  rw [add_zero, prof_flat hf]

end Box

/-! ### (d) Fresh clocks restricted to an earlier event -/

section Restrict

/-- (d) If every slice of S above a point of E has mass at most ε, then the pull-back of
(E × ·) ∩ S has mass at most ε ν(E). -/
lemma slice_restrict {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {μ : Measure X} {ν : Measure Y} {π : Measure Z} [SFinite ν] [SFinite π]
    {Ψ : X → Y × Z} (hΨ : MeasurePreserving Ψ μ (ν.prod π)) {E : Set Y} (hE : MeasurableSet E)
    {S : Set (Y × Z)} (hS : MeasurableSet S) {ε : ℝ≥0∞}
    (hsl : ∀ G ∈ E, π (Prod.mk G ⁻¹' S) ≤ ε) :
    μ (Ψ ⁻¹' (Prod.fst ⁻¹' E ∩ S)) ≤ ε * ν E := by
  have hA : MeasurableSet (Prod.fst ⁻¹' E ∩ S) := (measurable_fst hE).inter hS
  rw [hΨ.measure_preimage hA.nullMeasurableSet, Measure.prod_apply hA]
  calc ∫⁻ G, π (Prod.mk G ⁻¹' (Prod.fst ⁻¹' E ∩ S)) ∂ν
      ≤ ∫⁻ G, E.indicator (fun _ => ε) G ∂ν := by
        refine lintegral_mono fun G => ?_
        by_cases hG : G ∈ E
        · rw [Set.indicator_of_mem hG]
          exact (measure_mono (show Prod.mk G ⁻¹' (Prod.fst ⁻¹' E ∩ S) ⊆ Prod.mk G ⁻¹' S from
            fun z hz => hz.2)).trans (hsl G hG)
        · rw [Set.indicator_of_notMem hG]
          have h0 : Prod.mk G ⁻¹' (Prod.fst ⁻¹' E ∩ S) = ∅ := by
            ext z; simp [hG]
          rw [h0, measure_empty]
    _ = ε * ν E := lintegral_indicator_const hE ε

variable {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]

/-- (d) On the film: the earlier event E is read before s, the failure on the later film;
ρ(E ∩ fail) ≤ ε ρ(E). -/
lemma film_restrict (hcρ : MarkedClocks α ρ frames flags) (s : Time) {E : Set Film}
    (hE : MeasurableSet E) {S : Set (Film × Film)} (hS : MeasurableSet S) {ε : ℝ≥0∞}
    (hsl : ∀ G ∈ E, ρ (Prod.mk G ⁻¹' S) ≤ ε) :
    ρ (separate s ⁻¹' (Prod.fst ⁻¹' E ∩ S)) ≤ ε * ρ (early s ⁻¹' E) := by
  have h := slice_restrict (split_film hcρ s) hE hS hsl
  have e : pastLaw ρ s E = ρ (early s ⁻¹' E) := Measure.map_apply (early_meas s) hE
  rwa [e] at h

end Restrict

/-! ### (e) A polynomial 160th moment -/

section High

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

/-- (e) E|f_t(y) − t v|^160 ≤ C (1 + t)^160, uniformly in y: E:power-score-mgf at
θ = 1/(2D(1 + t)) and the bias bound. The witness C depends on α and the uniform deficit
constant only, although the statement places it after Ω, P, N and B. -/
theorem flat_high (hc : MarkedClocks α P N B) (hα : 0 < (α:ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : Time) (y : ℤ),
      Integrable (fun ω => |flat N B t y ω - t * velocity P N (marks ∘ B) 0| ^ (2 * pe)) P ∧
      ∫ ω, |flat N B t y ω - t * velocity P N (marks ∘ B) 0| ^ (2 * pe) ∂P ≤
        C * (1 + (t:ℝ)) ^ (2 * pe) := by
  obtain ⟨C₁, hC₁, hdef'⟩ := scoreDeficit α hα 0 le_rfl
  have hdef := hdef' Ω P N B hc
  have hD : 1 ≤ gainBound α 0 := gainBound_ge α le_rfl
  refine ⟨2 ^ (2 * pe) * ((2 * pe) ! * (2 * gainBound α 0) ^ (2 * pe) * (2 * Real.exp 1) +
    C₁ ^ (2 * pe)), by positivity, fun t y => ?_⟩
  have ht0 : (0:ℝ) ≤ t := t.coe_nonneg
  obtain ⟨θ, hθd⟩ : ∃ θ : ℝ, θ = 1 / (2 * gainBound α 0 * (1 + (t:ℝ))) := ⟨_, rfl⟩
  have hθ : 0 < θ := by rw [hθd]; positivity
  have hθle : |θ| ≤ 1 / (2 * gainBound α 0) := by
    rw [abs_of_pos hθ, hθd]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    nlinarith
  have hθle' : |-θ| ≤ 1 / (2 * gainBound α 0) := by rw [abs_neg]; exact hθle
  have hconc := scoreConcentration α hα 0 le_rfl Ω P N B hc 0 (by simp) y t
  have hd := hdef 0 (by simp) y t
  dsimp only at hconc hd
  obtain ⟨-, hd2, hd3⟩ := hd
  obtain ⟨-, -, hi₁, hb₁⟩ := hconc.1 θ hθle
  obtain ⟨-, -, hi₂, hb₂⟩ := hconc.1 (-θ) hθle'
  have hexp : gainBound α 0 ^ 2 * θ ^ 2 * t ≤ 1 := by
    have e : gainBound α 0 ^ 2 * θ ^ 2 * t = t / (4 * (1 + (t:ℝ)) ^ 2) := by
      rw [hθd]; field_simp; ring
    rw [e, div_le_one (by positivity)]
    nlinarith
  have hb₁' : (∫ ω, Real.exp (θ * (scoreFromZero N (marks ∘ B) .output 0 y t ω -
      ∫ z, scoreFromZero N (marks ∘ B) .output 0 y t z ∂P)) ∂P) ≤ Real.exp 1 :=
    hb₁.trans (Real.exp_le_exp.mpr hexp)
  have hb₂' : (∫ ω, Real.exp (-θ * (scoreFromZero N (marks ∘ B) .output 0 y t ω -
      ∫ z, scoreFromZero N (marks ∘ B) .output 0 y t z ∂P)) ∂P) ≤ Real.exp 1 := by
    rw [neg_sq] at hb₂; exact hb₂.trans (Real.exp_le_exp.mpr hexp)
  -- the bias
  have hbias : |(∫ z, scoreFromZero N (marks ∘ B) .output 0 y t z ∂P) -
      (t:ℝ) * velocity P N (marks ∘ B) 0| ≤ C₁ * (1 + (t:ℝ)) := by
    rw [abs_sub_comm, abs_of_nonneg hd2]
    calc (t:ℝ) * velocity P N (marks ∘ B) 0 -
          ∫ z, scoreFromZero N (marks ∘ B) .output 0 y t z ∂P ≤ C₁ * biasScale t := hd3
      _ ≤ C₁ * (1 + (t:ℝ)) := by gcongr; exact biasScale_le t
  -- the dominating function
  have hI : Integrable (fun ω => 2 ^ (2 * pe) * ((2 * pe) ! / θ ^ (2 * pe) *
      (Real.exp (θ * (scoreFromZero N (marks ∘ B) .output 0 y t ω -
        ∫ z, scoreFromZero N (marks ∘ B) .output 0 y t z ∂P)) +
       Real.exp (-θ * (scoreFromZero N (marks ∘ B) .output 0 y t ω -
        ∫ z, scoreFromZero N (marks ∘ B) .output 0 y t z ∂P))) +
      (C₁ * (1 + (t:ℝ))) ^ (2 * pe))) P :=
    ((hi₁.add hi₂).const_mul _ |>.add (integrable_const _)).const_mul _
  have hpt : ∀ ω, |flat N B t y ω - t * velocity P N (marks ∘ B) 0| ^ (2 * pe) ≤
      2 ^ (2 * pe) * ((2 * pe) ! / θ ^ (2 * pe) *
      (Real.exp (θ * (scoreFromZero N (marks ∘ B) .output 0 y t ω -
        ∫ z, scoreFromZero N (marks ∘ B) .output 0 y t z ∂P)) +
       Real.exp (-θ * (scoreFromZero N (marks ∘ B) .output 0 y t ω -
        ∫ z, scoreFromZero N (marks ∘ B) .output 0 y t z ∂P))) +
      (C₁ * (1 + (t:ℝ))) ^ (2 * pe)) := fun ω => by
    have hsplit : flat N B t y ω - t * velocity P N (marks ∘ B) 0 =
        (scoreFromZero N (marks ∘ B) .output 0 y t ω -
          ∫ z, scoreFromZero N (marks ∘ B) .output 0 y t z ∂P) +
        ((∫ z, scoreFromZero N (marks ∘ B) .output 0 y t z ∂P) -
          t * velocity P N (marks ∘ B) 0) := by
      simp only [flat]; ring
    rw [hsplit]
    refine (abs_add_pow_le _ _ _).trans ?_
    gcongr
    exact abs_pow_le_exp hθ (2 * pe)
  have hm : AEStronglyMeasurable
      (fun ω => |flat N B t y ω - t * velocity P N (marks ∘ B) 0| ^ (2 * pe)) P :=
    ((continuous_abs.measurable.comp_aemeasurable
      ((flat_aemeas hc t y).sub_const _)).pow_const _).aestronglyMeasurable
  have hInt : Integrable
      (fun ω => |flat N B t y ω - t * velocity P N (marks ∘ B) 0| ^ (2 * pe)) P :=
    hI.mono' hm (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (by positivity)]; exact hpt ω)
  refine ⟨hInt, (integral_mono hInt hI hpt).trans ?_⟩
  have hI' : Integrable (fun ω => (2 * pe) ! / θ ^ (2 * pe) *
      (Real.exp (θ * (scoreFromZero N (marks ∘ B) .output 0 y t ω -
        ∫ z, scoreFromZero N (marks ∘ B) .output 0 y t z ∂P)) +
       Real.exp (-θ * (scoreFromZero N (marks ∘ B) .output 0 y t ω -
        ∫ z, scoreFromZero N (marks ∘ B) .output 0 y t z ∂P)))) P := (hi₁.add hi₂).const_mul _
  rw [integral_const_mul, integral_add hI' (integrable_const _), integral_const_mul,
    integral_add hi₁ hi₂]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hθk : ((2 * pe) ! : ℝ) / θ ^ (2 * pe) =
      (2 * pe) ! * (2 * gainBound α 0) ^ (2 * pe) * (1 + (t:ℝ)) ^ (2 * pe) := by
    rw [hθd, one_div, inv_pow, div_inv_eq_mul, mul_pow, mul_assoc]
  rw [hθk]
  have hsum : (∫ ω, Real.exp (θ * (scoreFromZero N (marks ∘ B) .output 0 y t ω -
        ∫ z, scoreFromZero N (marks ∘ B) .output 0 y t z ∂P)) ∂P) +
      (∫ ω, Real.exp (-θ * (scoreFromZero N (marks ∘ B) .output 0 y t ω -
        ∫ z, scoreFromZero N (marks ∘ B) .output 0 y t z ∂P)) ∂P) ≤ 2 * Real.exp 1 := by
    linarith
  have hk0 : (0:ℝ) ≤ (2 * pe) ! * (2 * gainBound α 0) ^ (2 * pe) * (1 + (t:ℝ)) ^ (2 * pe) := by
    positivity
  have h1 := mul_le_mul_of_nonneg_left hsum hk0
  have e : (C₁ * (1 + (t:ℝ))) ^ (2 * pe) = C₁ ^ (2 * pe) * (1 + (t:ℝ)) ^ (2 * pe) := mul_pow _ _ _
  rw [e]
  have h2 : (0:ℝ) ≤ 2 ^ (2 * pe) := by positivity
  calc _ ≤ 2 ^ (2 * pe) * ((2 * pe) ! * (2 * gainBound α 0) ^ (2 * pe) * (1 + (t:ℝ)) ^ (2 * pe) *
        (2 * Real.exp 1) + C₁ ^ (2 * pe) * (1 + (t:ℝ)) ^ (2 * pe)) := by
        gcongr
    _ = _ := by ring

end High

section HighFilm

variable {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]

/-- (e) E X_t^160 ≤ C (2t + 1)(1 + t)^160 on the film model. -/
theorem Xr_high (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : Time,
      Integrable (fun f => Xr frames flags (velocity ρ frames (marks ∘ flags) 0) t f ^ (2 * pe))
        ρ ∧
      ∫ f, Xr frames flags (velocity ρ frames (marks ∘ flags) 0) t f ^ (2 * pe) ∂ρ ≤
        C * (2 * (t:ℝ) + 1) * (1 + (t:ℝ)) ^ (2 * pe) := by
  obtain ⟨C, hC, h⟩ := flat_high hcρ hα
  refine ⟨C, hC, fun t => ?_⟩
  have hi : ∀ y ∈ sites t, Integrable (fun f =>
      |flat frames flags t y f - t * velocity ρ frames (marks ∘ flags) 0| ^ (2 * pe)) ρ :=
    fun y _ => (h t y).1
  have hS := integrable_finsetSum (sites t) hi
  have hpt : ∀ f, Xr frames flags (velocity ρ frames (marks ∘ flags) 0) t f ^ (2 * pe) ≤
      ∑ y ∈ sites t,
        |flat frames flags t y f - t * velocity ρ frames (marks ∘ flags) 0| ^ (2 * pe) := by
    intro f
    obtain ⟨y, hy, he⟩ := Finset.exists_mem_eq_sup' ⟨0, zero_mem_sites t⟩
      (fun y => max (flat frames flags t y f - t * velocity ρ frames (marks ∘ flags) 0) 0)
    have hX : Xr frames flags (velocity ρ frames (marks ∘ flags) 0) t f =
        max (flat frames flags t y f - t * velocity ρ frames (marks ∘ flags) 0) 0 := he
    rw [hX]
    have h1 : max (flat frames flags t y f - t * velocity ρ frames (marks ∘ flags) 0) 0 ^ (2 * pe)
        ≤ |flat frames flags t y f - t * velocity ρ frames (marks ∘ flags) 0| ^ (2 * pe) :=
      pow_le_pow_left₀ (le_max_right _ _)
        (max_le (le_abs_self _) (abs_nonneg _)) _
    exact h1.trans (Finset.single_le_sum (f := fun y =>
      |flat frames flags t y f - t * velocity ρ frames (marks ∘ flags) 0| ^ (2 * pe))
      (fun _ _ => by positivity) hy)
  have hm : AEStronglyMeasurable
      (fun f => Xr frames flags (velocity ρ frames (marks ∘ flags) 0) t f ^ (2 * pe)) ρ :=
    ((Xr_film_aemeas hcρ _ t).pow_const _).aestronglyMeasurable
  have hInt : Integrable
      (fun f => Xr frames flags (velocity ρ frames (marks ∘ flags) 0) t f ^ (2 * pe)) ρ :=
    hS.mono' hm (ae_of_all _ fun f => by
      rw [Real.norm_of_nonneg (pow_nonneg (Xr_nonneg _ _ _) _)]; exact hpt f)
  refine ⟨hInt, (integral_mono hInt hS hpt).trans ?_⟩
  rw [integral_finsetSum _ hi]
  calc _ ≤ ∑ _y ∈ sites t, C * (1 + (t:ℝ)) ^ (2 * pe) := sum_le_sum fun y _ => (h t y).2
    _ = (sites t).card * (C * (1 + (t:ℝ)) ^ (2 * pe)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 * (t:ℝ) + 1) * (C * (1 + (t:ℝ)) ^ (2 * pe)) :=
        mul_le_mul_of_nonneg_right (card_sites t) (by positivity)
    _ = _ := by ring

end HighFilm

/-! ### (f) Translation of the flat reward under pastLaw -/

section Reward

variable {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]

/-- (f) The flat rewards of one fresh window, read from site k on, have the law of the flat
rewards read from 0 on. -/
lemma fr_shift (hcρ : MarkedClocks α ρ frames flags) (t : Time) (k : ℤ)
    {Φ : (ℤ → ℝ) → ℝ} (hΦ : Measurable Φ) :
    ∫ G, Φ (fun y => fr t G (y + k)) ∂(pastLaw ρ t) = ∫ G, Φ (fun y => fr t G y) ∂(pastLaw ρ t) := by
  have m1 : Measurable fun G => Φ (fun y => fr t G (y + k)) :=
    hΦ.comp (Measurable.of_eval fun y => fr_meas t (y + k))
  have m2 : Measurable fun G => Φ (fun y => fr t G y) :=
    hΦ.comp (Measurable.of_eval fun y => fr_meas t y)
  have e1 : ∫ G, Φ (fun y => fr t G (y + k)) ∂(pastLaw ρ t) =
      ∫ f, Φ (fun y => fr t (early t f) (y + k)) ∂ρ :=
    integral_map (early_meas t).aemeasurable m1.aestronglyMeasurable
  have e2 : ∫ G, Φ (fun y => fr t G y) ∂(pastLaw ρ t) =
      ∫ f, Φ (fun y => fr t (early t f) y) ∂ρ :=
    integral_map (early_meas t).aemeasurable m2.aestronglyMeasurable
  rw [e1, e2]
  exact prof_shift hcρ t k hΦ

/-- (f) One flat reward: E ψ(f_t(k)) = E ψ(f_t(0)) under pastLaw. -/
lemma fr_shift_pt (hcρ : MarkedClocks α ρ frames flags) (t : Time) (k : ℤ) {ψ : ℝ → ℝ}
    (hψ : Measurable ψ) :
    ∫ G, ψ (fr t G k) ∂(pastLaw ρ t) = ∫ G, ψ (fr t G 0) ∂(pastLaw ρ t) := by
  have h := fr_shift hcρ t k (Φ := fun g => ψ (g 0)) (hψ.comp (measurable_pi_apply 0))
  simpa only [zero_add] using h

end Reward

end TetrominoDeposition.Cell.Edge
