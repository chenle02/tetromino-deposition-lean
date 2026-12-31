/-
Le Chen. E:mix-12, `UniformProfileGradient`, from the common start, the
upper half of L:mix-profile and L:mix-a7. In sticky units a path to an output starts within a
distance which is a sum of two Poisson variables of mean s, so the second moment is bounded
uniformly in α. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.ComparisonStart
public import TetrominoDeposition.Mix.ComparisonProfile
public import TetrominoDeposition.Cell.ReachClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Real Filter

namespace TetrominoDeposition.Mix.Comparison

open Graphical Cell Endgame Cell.TwoProfiles
open Ages (Diagram)

universe v

/-! ### The range of the starts -/

lemma le_oscillation {n : ℕ} {y i : ℤ} (P : Profile ℝ) (h : |i - y| ≤ n) :
    |P i - P y| ≤ Gaussian.oscillation n y P := by
  have h' := Finset.le_sup' (s := Gaussian.radius n) (fun j => |P (y + j) - P y|)
    (Finset.mem_Icc.mpr (abs_le.mp h))
  rw [add_sub_cancel] at h'
  exact h'

/-- The profile changes the flat height at k by its value at k, up to its oscillation over the
range of the starts. -/
lemma height_range {n : Counts} (hn : good n) (b : Bits) (t : Time) (k : ℤ) (h : Profile ℝ) {o : ℝ}
    (ho : ∀ i : ℤ, |i - k| ≤ ((outward true n b 0 t k + outward false n b 0 t k : ℕ) : ℤ) →
      |h i - h k| ≤ o) :
    |height n b t k h - height n b t k 0 - h k| ≤ o := by
  have ht : (0 : Time) ≤ t := zero_le
  have hr : ∀ x q : ℤ, passage n (marks b) 0 t x k = q → |h x - h k| ≤ o := fun x q hq => by
    have hc : canReach n b 0 t x k := by
      rw [canReach, hq]
      exact WithBot.coe_ne_bot
    have := (reach_interval hn ht).1 hc
    refine ho x (abs_le.2 ⟨?_, ?_⟩) <;> push_cast <;> omega
  obtain ⟨x, q, hq, he⟩ := winner hn ht (marks b) h k
  obtain ⟨x', q', hq', he'⟩ := winner hn ht (marks b) (0 : Profile ℝ) k
  have h1 := score_le hn ht (0 : Profile ℝ) hq
  have h2 := score_le hn ht h hq'
  have a1 := abs_le.1 (hr x q hq)
  have a2 := abs_le.1 (hr x' q' hq')
  simp only [Pi.zero_apply, zero_add] at h1 he'
  change |flow realStep n (marks b) 0 h t k - flow realStep n (marks b) 0 0 t k - h k| ≤ o
  exact abs_le.2 ⟨by linarith, by linarith⟩

variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

/-- The number of sites on which the height at k depends. -/
def width (s : ℝ) (k : ℤ) (ω : S) : ℕ :=
  outward true (X.N ω) (X.B ω) 0 (X.physical s) k + outward false (X.N ω) (X.B ω) 0 (X.physical s) k

lemma width_mean {s : ℝ} (hs : 0 ≤ s) (k : ℤ) :
    Integrable (fun ω => (width X s k ω : ℝ)) X.law ∧ ∫ ω, (width X s k ω : ℝ) ∂X.law = 2 * s := by
  have h (r : Bool) := outward_average X.clocks (zero_le (a := X.physical s)) k r
  have e : (fun ω => (width X s k ω : ℝ)) = fun ω =>
      (outward true (X.N ω) (X.B ω) 0 (X.physical s) k : ℝ) +
        outward false (X.N ω) (X.B ω) 0 (X.physical s) k := by
    funext ω
    simp [width]
  have ha : (X.α : ℝ) * (X.physical s - (0 : Time)) = s := by
    rw [physical_coe X hs, NNReal.coe_zero, sub_zero, mul_div_cancel₀ _ X.pos.ne']
  rw [e]
  refine ⟨(h true).1.add (h false).1, ?_⟩
  rw [integral_add (h true).1 (h false).1, (h true).2, (h false).2, ha]
  ring

/-! ### The second moment -/

/-- A sticky profile in physical units. -/
def toPhysical (P : Profile ℝ) : Profile ℝ := fun i => P i / X.d

lemma toPhysical_meas : Measurable (toPhysical X) :=
  Measurable.of_eval fun i => (measurable_pi_apply i).div_const _

lemma change_meas (s : ℝ) (k : ℤ) : Measurable fun p : S × Profile ℝ =>
    height (X.N p.1) (X.B p.1) (X.physical s) k p.2 - height (X.N p.1) (X.B p.1) (X.physical s) k 0 := by
  have h1 : Measurable fun p : S × Profile ℝ => (X.N p.1, X.B p.1) :=
    (X.clocks.1.1.comp measurable_fst).prodMk (X.clocks.2.1.comp measurable_fst)
  exact ((height_meas (X.physical s) k).comp (h1.prodMk measurable_snd)).sub
    ((height_meas (X.physical s) k).comp (h1.prodMk measurable_const))

theorem change_square {ν : Measure (Profile ℝ)} [IsProbabilityMeasure ν] {B s : ℝ}
    (hs : 0 ≤ s) (h0 : ∀ᵐ P ∂ν, P 0 = 0)
    (hosc : ∀ (n : ℕ) (y : ℤ), Integrable (fun P => Gaussian.oscillation n y P ^ 2) ν ∧
      ∫ P, Gaussian.oscillation n y P ^ 2 ∂ν ≤ B * n) {k m : ℕ} (hk : k ≤ m) :
    let U := fun p : S × Profile ℝ =>
      height (X.N p.1) (X.B p.1) (X.physical s) k (toPhysical X p.2) -
        height (X.N p.1) (X.B p.1) (X.physical s) k 0
    Integrable (fun p => U p ^ 2) (X.law.prod ν) ∧
      ∫ p, U p ^ 2 ∂X.law.prod ν ≤ (4 * B * s + 2 * B * m) / X.d ^ 2 := by
  intro U
  have hd := X.d_pos
  have hU : Measurable fun p => U p ^ 2 :=
    ((change_meas X s k).comp (measurable_fst.prodMk ((toPhysical_meas X).comp measurable_snd))).pow_const 2
  let W := width X s k
  obtain ⟨hWi, hWm⟩ := width_mean X hs k
  let G := fun (ω : S) (P : Profile ℝ) => (2 * Gaussian.oscillation (W ω) k P ^ 2 +
    2 * Gaussian.oscillation m 0 P ^ 2) / X.d ^ 2
  have hGi (ω : S) : Integrable (G ω) ν :=
    (((hosc (W ω) k).1.const_mul 2).add ((hosc m 0).1.const_mul 2)).div_const _
  have hGm (ω : S) : ∫ P, G ω P ∂ν ≤ (2 * (B * W ω) + 2 * (B * m)) / X.d ^ 2 := by
    simp only [G]
    rw [integral_div, integral_add ((hosc (W ω) k).1.const_mul 2) ((hosc m 0).1.const_mul 2),
      integral_const_mul, integral_const_mul]
    have h1 := (hosc (W ω) k).2
    have h2 := (hosc m 0).2
    gcongr
  have hpt : ∀ᵐ ω ∂X.law, ∀ᵐ P ∂ν, U (ω, P) ^ 2 ≤ G ω P := by
    filter_upwards [(depth_and_good X.clocks.1).2] with ω hn
    filter_upwards [h0] with P hP
    have h1 : |U (ω, P) - toPhysical X P k| ≤ Gaussian.oscillation (W ω) k P / X.d := by
      refine height_range hn (X.B ω) (X.physical s) k (toPhysical X P) fun i hi => ?_
      simp only [toPhysical]
      rw [← sub_div, abs_div, abs_of_pos hd]
      exact div_le_div_of_nonneg_right (le_oscillation P hi) hd.le
    have h2 : |toPhysical X P k| ≤ Gaussian.oscillation m 0 P / X.d := by
      simp only [toPhysical]
      rw [abs_div, abs_of_pos hd]
      refine div_le_div_of_nonneg_right ?_ hd.le
      have := le_oscillation (n := m) (y := 0) (i := k) P (by simpa using hk)
      rwa [hP, sub_zero] at this
    have h3 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
    have h4 := sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
    have h5 : G ω P = 2 * (Gaussian.oscillation (W ω) k P / X.d) ^ 2 +
        2 * (Gaussian.oscillation m 0 P / X.d) ^ 2 := by
      simp only [G]
      ring
    rw [h5]
    nlinarith [sq_nonneg (U (ω, P) - 2 * toPhysical X P k)]
  have hin : ∀ᵐ ω ∂X.law, Integrable (fun P => U (ω, P) ^ 2) ν := by
    filter_upwards [hpt] with ω h
    refine (hGi ω).mono' (hU.comp measurable_prodMk_left).aestronglyMeasurable ?_
    filter_upwards [h] with P hP
    rwa [Real.norm_of_nonneg (sq_nonneg _)]
  have hle : ∀ᵐ ω ∂X.law, ∫ P, U (ω, P) ^ 2 ∂ν ≤ (2 * (B * W ω) + 2 * (B * m)) / X.d ^ 2 := by
    filter_upwards [hpt, hin] with ω h hi
    exact (integral_mono_ae hi (hGi ω) h).trans (hGm ω)
  have hRi : Integrable (fun ω => (2 * (B * W ω) + 2 * (B * m)) / X.d ^ 2) X.law :=
    (((hWi.const_mul B).const_mul 2).add (integrable_const _)).div_const _
  have hI : Integrable (fun p => U p ^ 2) (X.law.prod ν) := by
    rw [integrable_prod_iff hU.aestronglyMeasurable]
    refine ⟨hin, hRi.mono' hU.aestronglyMeasurable.norm.integral_prod_right' ?_⟩
    filter_upwards [hle] with ω h
    simp only [Real.norm_eq_abs, abs_pow, sq_abs]
    rwa [abs_of_nonneg (integral_nonneg fun P => sq_nonneg _)]
  refine ⟨hI, ?_⟩
  rw [integral_prod _ hI]
  refine (integral_mono_ae hI.integral_prod_left hRi hle).trans (le_of_eq ?_)
  rw [integral_div, integral_add ((hWi.const_mul B).const_mul 2) (integrable_const _),
    integral_const_mul, integral_const_mul, hWm, integral_const, probReal_univ, one_smul]
  ring

/-! ### The size of the scale -/

lemma scale_square {s A : ℝ} (hs : 0 ≤ s) (hA : IsScale X s A) : A ^ 2 ≤ s := by
  have hA0 := hA.pos
  have hd := X.d_pos
  have hq : X.d ^ 2 = (X.α : ℝ) := Real.sq_sqrt X.pos.le
  have h := (le_abs_self _).trans (sharp_tilt X.clocks (1 / A / X.d) (0 / X.d))
  have h1 : X.speed (1 / A) - X.speed 0 ≤ 1 / A := by
    simp only [Diagram.speed]
    rw [sub_sub_sub_cancel_right, ← sub_div, div_le_iff₀ hd]
    refine h.trans (le_of_eq ?_)
    rw [zero_div, sub_zero, abs_of_pos (by positivity), ← hq]
    field_simp
  have h2 := mul_le_mul_of_nonneg_left h1 hs
  rw [hA.2, mul_one_div, le_div_iff₀ hA0] at h2
  linarith [sq A]

/-! ### The stationary law in physical units -/

section Law

variable {ν : Measure (Profile ℝ)} [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
lemma physical_mean {i : ℤ} (h : Integrable (fun P => P i) ν ∧ ∫ P, P i ∂ν = 0) :
    Integrable (fun P => P i) (ν.map (toPhysical X)) ∧
      ∫ P, P i ∂ν.map (toPhysical X) = 0 := by
  have hm : AEStronglyMeasurable (fun P : Profile ℝ => P i) (ν.map (toPhysical X)) :=
    (measurable_pi_apply i).aestronglyMeasurable
  refine ⟨(integrable_map_measure hm (toPhysical_meas X).aemeasurable).2 (h.1.div_const X.d), ?_⟩
  rw [integral_map (toPhysical_meas X).aemeasurable hm]
  change ∫ P, P i / X.d ∂ν = 0
  rw [integral_div, h.2, zero_div]

omit [IsProbabilityMeasure ν] in
lemma physical_shift {i : ℤ} (h : HasLaw (fun P => Ages.repin (shift i P)) ν ν) :
    HasLaw (fun P => Ages.repin (shift i P)) (ν.map (toPhysical X)) (ν.map (toPhysical X)) := by
  have hm : Measurable fun P : Profile ℝ => Ages.repin (shift i P) :=
    Measurable.of_eval fun z => (measurable_pi_apply (z + i)).sub (measurable_pi_apply (0 + i))
  refine ⟨hm.aemeasurable, ?_⟩
  have e : (fun P : Profile ℝ => Ages.repin (shift i P)) ∘ toPhysical X =
      toPhysical X ∘ fun P => Ages.repin (shift i P) := by
    funext P z
    simp only [Function.comp_apply, Ages.repin, shift, toPhysical]
    ring
  rw [Measure.map_map hm (toPhysical_meas X), e, ← Measure.map_map (toPhysical_meas X) hm, h.map_eq]

/-- The space of the statement carries the space of the comparison. -/
lemma physical_space : MeasurePreserving (fun z : Profile ℝ × S => (z.2, toPhysical X z.1))
    (ν.prod X.law) (X.law.prod (ν.map (toPhysical X))) := by
  have h1 : MeasurePreserving (Prod.map id (toPhysical X)) (X.law.prod ν)
      (X.law.prod (ν.map (toPhysical X))) :=
    (MeasurePreserving.id X.law).prod ⟨toPhysical_meas X, rfl⟩
  exact h1.comp Measure.measurePreserving_swap

lemma evolve_height (s : ℝ) (P : Profile ℝ) (ω : S) (i : ℤ) : X.evolve s P ω i =
    X.d * height (X.N ω) (X.B ω) (X.physical s) i (toPhysical X P) - X.drift * s := rfl

lemma physical_gain {s : ℝ} (hs : 0 ≤ s) {i : ℤ}
    (h : Integrable (X.current s i) (ν.prod X.law) ∧ ∫ z, X.current s i z ∂ν.prod X.law = 0) :
    let g := fun p : S × Profile ℝ => height (X.N p.1) (X.B p.1) (X.physical s) i p.2 - p.2 i
    Integrable g (X.law.prod (ν.map (toPhysical X))) ∧
      ∫ p, g p ∂X.law.prod (ν.map (toPhysical X)) = (X.physical s : ℝ) * rate X := by
  intro g
  have hφ := physical_space X (ν := ν)
  have hd := X.d_pos.ne'
  have hg : Measurable g :=
    ((height_meas (X.physical s) i).comp (((X.clocks.1.1.comp measurable_fst).prodMk
      (X.clocks.2.1.comp measurable_fst)).prodMk measurable_snd)).sub
        ((measurable_pi_apply i).comp measurable_snd)
  have e : (fun z : Profile ℝ × S => g (z.2, toPhysical X z.1)) =
      fun z => X.current s i z / X.d + (X.physical s : ℝ) * rate X := by
    funext z
    simp only [g, Diagram.current, evolve_height]
    have h1 : toPhysical X z.1 i = z.1 i / X.d := rfl
    rw [h1, div_add' _ _ _ hd, eq_div_iff hd]
    have h2 := physical_rate X hs
    have h3 : z.1 i / X.d * X.d = z.1 i := div_mul_cancel₀ _ hd
    linear_combination -h3 - h2
  have hi : Integrable (fun z : Profile ℝ × S => g (z.2, toPhysical X z.1)) (ν.prod X.law) := by
    rw [e]
    exact (h.1.div_const _).add (integrable_const _)
  refine ⟨(hφ.integrable_comp hg.aestronglyMeasurable).1 hi, ?_⟩
  rw [← hφ.map_eq, integral_map hφ.measurable.aemeasurable hg.aestronglyMeasurable, e,
    integral_add (h.1.div_const _) (integrable_const _), integral_div, h.2, zero_div, zero_add,
    integral_const, probReal_univ, one_smul]

end Law

/-! ### The common start in physical units -/

lemma start_loss {s : ℝ} (hs : 0 ≤ s) {x y : ℤ} {p : ℝ} {ω : S} (hn : good (X.N ω))
    (h : X.HasScore 0 s 0 x y ω p) :
    passage (X.N ω) (marks (X.B ω)) 0 (X.physical s) x y ≠ ⊥ ∧
      height (X.N ω) (X.B ω) (X.physical s) y 0 -
        fromStart (X.N ω) (marks (X.B ω)) (X.physical s) x y = (X.score 0 s 0 y ω - p) / X.d ∧
      p ≤ X.score 0 s 0 y ω := by
  obtain ⟨k, hk, rfl⟩ := h
  rw [slab_zero] at hk
  replace hk : passage (X.N ω) (marks (X.B ω)) 0 (X.physical s) x y = k := hk
  have hd := X.d_pos
  have h1 := score_le hn (zero_le (a := X.physical s)) (0 : Profile ℝ) hk
  simp only [Pi.zero_apply, zero_add] at h1
  have h2 : (k : ℝ) ≤ height (X.N ω) (X.B ω) (X.physical s) y 0 := h1
  have h3 : fromStart (X.N ω) (marks (X.B ω)) (X.physical s) x y = k := by
    rw [fromStart, hk]
    rfl
  rw [flat_real X hs y hn, h3]
  refine ⟨by rw [hk]; exact WithBot.coe_ne_bot, ?_, ?_⟩
  · rw [eq_div_iff hd.ne']
    ring
  · linarith [mul_le_mul_of_nonneg_left h2 hd.le]

lemma bothEnds_of {s K ε : ℝ} {m : ℕ} (hs : 0 ≤ s) (hε : 0 < ε) (h : CommonStart X s m K ε) :
    ∃ R, BothEnds X.law X.N X.B (X.physical s) m R (K / X.d) (2 * ε) := by
  obtain ⟨E, x, L, hE, hx, hL, hpt, hK, hprob⟩ := h
  have hd := X.d_pos
  obtain ⟨R, hR⟩ := exists_range (P := X.law) hx hε
  have hgood : ∀ᵐ ω ∂X.law, good (X.N ω) := (depth_and_good X.clocks.1).2
  obtain ⟨Z, hZ, hZm, hZ0⟩ := exists_measurable_superset_of_null (ae_iff.mp hgood)
  have hB : MeasurableSet {ω | |x ω| ≤ (R : ℤ)} :=
    hx (show MeasurableSet {z : ℤ | |z| ≤ (R : ℤ)} from (to_countable _).measurableSet)
  let A := (E ∩ Zᶜ) ∩ {ω | |x ω| ≤ (R : ℤ)}
  have hA : MeasurableSet A := (hE.inter hZm.compl).inter hB
  have hn : ∀ ω ∈ Zᶜ, good (X.N ω) := fun ω hω => by
    by_contra h
    exact hω (hZ h)
  have hL0 : 0 ≤ᵐ[X.law.restrict E] L := by
    rw [EventuallyLE, ae_restrict_iff' hE]
    filter_upwards [hgood] with ω hω hωE
    obtain ⟨p, q, hp, -, hlp, -⟩ := hpt ω hωE
    have := (start_loss X hs hω hp).2.2
    change (0 : ℝ) ≤ L ω
    linarith
  refine ⟨R, A, fun ω => if |x ω| ≤ (R : ℤ) then x ω else 0, fun ω => L ω / X.d, hA,
    Measurable.ite hB hx measurable_const, fun ω => ?_, hL.div_const _, fun ω hω => ?_, ?_, ?_⟩
  · by_cases h : |x ω| ≤ (R : ℤ)
    · simpa only [ite_eq_left h] using h
    · simp [h]
  · have hxR : |x ω| ≤ (R : ℤ) := hω.2
    have hg := hn ω hω.1.2
    obtain ⟨p, q, hp, hq, hlp, hlq⟩ := hpt ω hω.1.1
    obtain ⟨a1, a2, -⟩ := start_loss X hs hg hp
    obtain ⟨b1, b2, -⟩ := start_loss X hs hg hq
    simp only [ite_eq_left hxR]
    exact ⟨hg, a1, b1, a2.trans_le (div_le_div_of_nonneg_right hlp hd.le),
      b2.trans_le (div_le_div_of_nonneg_right hlq hd.le)⟩
  · rw [integral_div]
    refine div_le_div_of_nonneg_right (le_trans ?_ hK) hd.le
    exact setIntegral_mono_set hL.integrableOn hL0
      (Eventually.of_forall fun ω (hω : ω ∈ A) => hω.1.1)
  · have hc : Aᶜ ⊆ (Eᶜ ∪ Z) ∪ {ω | (R : ℤ) < |x ω|} := fun ω hω => by
      by_contra h
      simp only [mem_union, mem_compl_iff, mem_ofPred_eq, not_or, not_not, not_lt] at h
      exact hω ⟨⟨h.1.1, h.1.2⟩, h.2⟩
    have hz : X.law.real Z = 0 := by rw [Measure.real, hZ0]; rfl
    have h1 := measureReal_mono (μ := X.law) hc
    have h2 := measureReal_union_le (μ := X.law) (Eᶜ ∪ Z) {ω | (R : ℤ) < |x ω|}
    have h3 := measureReal_union_le (μ := X.law) Eᶜ Z
    linarith

/-! ### The gradient -/

/-- **E:mix-12.** -/
theorem profileGradient_of (hst : UniformCommonStart.{v}) (hu : UniformProfileUpper.{v})
    (hdis : UniformDisplacement.{v}) : UniformProfileGradient.{v} := by
  obtain ⟨f, K₀, s₀, hf, hf1, hK₀, hs₀, hstart⟩ := hst
  obtain ⟨O, hO⟩ := hu
  obtain ⟨M, c₁, C₁, hM, hc₁, hC₁, hdis⟩ := hdis
  let B := |O 2|
  have hB : 0 ≤ B := abs_nonneg _
  refine ⟨8 * (M + K₀) / f + 4 * (3 * B + 1), s₀, by positivity, hs₀,
    fun S _ X ν s A hν hs hA i => ?_⟩
  have hs1 : 1 ≤ s := hs₀.trans hs
  have hs0 : 0 < s := one_pos.trans_le hs1
  have hA0 := hA.pos
  have hA1 : 1 ≤ A := hA.1
  have hd := X.d_pos
  have hAs := scale_square X hs0.le hA
  have : IsProbabilityMeasure ν := hν.1
  obtain ⟨⟨hsite, hev⟩, hosc⟩ := hO S X ν hν
  obtain ⟨-, hcur⟩ := hev s hs0.le
  obtain ⟨hmZ, hcs⟩ := hstart S X s A hs hA
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (zero_le_one.trans hmZ)
  rw [hm] at hmZ hcs
  have hm1 : 1 ≤ m := by exact_mod_cast hmZ
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hmle : (m : ℝ) ≤ f * A ^ 2 := by
    have := Int.floor_le (f * A ^ 2)
    rw [hm] at this
    exact_mod_cast this
  have hmge : f * A ^ 2 ≤ 2 * m := by
    have := Int.lt_floor_add_one (f * A ^ 2)
    rw [hm] at this
    push_cast at this
    linarith
  have hms : (m : ℝ) ≤ s := hmle.trans ((mul_le_of_le_one_left (sq_nonneg A) hf1).trans hAs)
  obtain ⟨R, hb⟩ := bothEnds_of X hs0.le (by positivity) hcs
  -- the oscillation of the stationary profile
  have hosc' : ∀ (n : ℕ) (y : ℤ), Integrable (fun P => Gaussian.oscillation n y P ^ 2) ν ∧
      ∫ P, Gaussian.oscillation n y P ^ 2 ∂ν ≤ B * n := fun n y => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have e : (fun P => Gaussian.oscillation 0 y P ^ 2) = fun _ => (0 : ℝ) := by
        funext P
        simp [Gaussian.oscillation, Gaussian.radius]
      rw [e]
      simp
    · obtain ⟨h1, h2⟩ := hosc 2 n y one_le_two hn
      refine ⟨h1, h2.trans ?_⟩
      have e : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
      rw [e, rpow_one]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg n)
  -- the inputs of the comparison
  let σ := ν.map (toPhysical X)
  have : IsProbabilityMeasure σ :=
    ⟨by rw [Measure.map_apply (toPhysical_meas X) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hψ : MeasurePreserving (Prod.map id (toPhysical X)) (X.law.prod ν) (X.law.prod σ) :=
    (MeasurePreserving.id X.law).prod ⟨toPhysical_meas X, rfl⟩
  let KU := 6 * B * s / X.d ^ 2
  have hsecond : ∀ k : ℕ, k ≤ m →
      Integrable (fun p : S × Profile ℝ =>
        (height (X.N p.1) (X.B p.1) (X.physical s) k p.2 -
          height (X.N p.1) (X.B p.1) (X.physical s) k 0) ^ 2) (X.law.prod σ) ∧
      (∫ p, (height (X.N p.1) (X.B p.1) (X.physical s) k p.2 -
          height (X.N p.1) (X.B p.1) (X.physical s) k 0) ^ 2 ∂X.law.prod σ) ≤ KU := fun k hk => by
    obtain ⟨h1, h2⟩ := change_square X hs0.le hν.2.1 hosc' hk
    have hmeas := ((change_meas X s k).pow_const 2).aestronglyMeasurable (μ := X.law.prod σ)
    refine ⟨(hψ.integrable_comp hmeas).1 h1, ?_⟩
    rw [← hψ.map_eq, integral_map hψ.measurable.aemeasurable (by rw [hψ.map_eq]; exact hmeas)]
    refine le_trans h2 (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
    nlinarith
  obtain ⟨-, hdev⟩ := hdis S X s A hs1 hA
  obtain ⟨-, hsi, hsm⟩ := hdev s hs0.le le_rfl
  have hflat : ∀ k : ℤ, (X.physical s : ℝ) * rate X - 2 * (M * A) / X.d ≤
      ∫ ω, height (X.N ω) (X.B ω) (X.physical s) k 0 ∂X.law := fun k => by
    obtain ⟨h1, h2⟩ := flat_mean_all hs0.le (mul_pos hM hA0) hsi hsm k
    have h3 := (abs_integral_le_integral_abs (μ := X.law) (f := fun ω =>
      height (X.N ω) (X.B ω) (X.physical s) k 0 - (X.physical s : ℝ) * rate X)).trans h2
    have h4 : Integrable (fun ω => height (X.N ω) (X.B ω) (X.physical s) k 0) X.law :=
      (h1.add (integrable_const ((X.physical s : ℝ) * rate X))).congr
        (Eventually.of_forall fun ω => sub_add_cancel _ _)
    rw [integral_sub h4 (integrable_const _), integral_const, probReal_univ, one_smul] at h3
    linarith [(abs_le.1 h3).1]
  have key := profile_gap (P := X.law) (N := X.N) (M := X.B) (σ := σ) (v₀ := rate X) X.clocks
    (X.physical s) (fun i => physical_shift X (hsite i).2.2)
    (fun i => physical_mean X ⟨(hsite i).1, (hsite i).2.1⟩)
    (fun i => physical_gain X hs0.le (hcur i)) hm1 (l := X.d / s ^ 5) (by positivity) hb hflat
    hsecond i
  obtain ⟨hZi, hZle⟩ := key
  -- back to sticky units
  have hφ := physical_space X (ν := ν)
  intro V
  let Z := fun p : S × Profile ℝ =>
    (height (X.N p.1) (X.B p.1) (X.physical s) (i+1) p.2 -
      height (X.N p.1) (X.B p.1) (X.physical s) i p.2) -
    (height (X.N p.1) (X.B p.1) (X.physical s) (i+1) 0 -
      height (X.N p.1) (X.B p.1) (X.physical s) i 0)
  have hVZ : (fun z : Profile ℝ × S => X.d * Z (z.2, toPhysical X z.1)) =ᵐ[ν.prod X.law] V := by
    have hg : ∀ᵐ z : Profile ℝ × S ∂ν.prod X.law, good (X.N z.2) :=
      Measure.quasiMeasurePreserving_snd.ae (depth_and_good X.clocks.1).2
    filter_upwards [hg] with z hz
    simp only [V, Z, evolve_height, flat_real X hs0.le _ hz]
    ring
  have hZ1 : Integrable (fun z : Profile ℝ × S => Z (z.2, toPhysical X z.1)) (ν.prod X.law) :=
    (hφ.integrable_comp hZi.aestronglyMeasurable).2 hZi
  refine ⟨(hZ1.const_mul X.d).congr hVZ, ?_⟩
  have e1 : ∫ z, |V z| ∂ν.prod X.law = X.d * ∫ p, |Z p| ∂X.law.prod σ := by
    rw [← integral_congr_ae (hVZ.mono fun z h => congrArg abs h)]
    simp only [abs_mul, abs_of_pos hd]
    rw [integral_const_mul, ← hφ.map_eq, integral_map hφ.measurable.aemeasurable
      (by rw [hφ.map_eq]; exact hZi.abs.aestronglyMeasurable)]
  rw [e1]
  have h1 := mul_le_mul_of_nonneg_left hZle hd.le
  refine h1.trans ?_
  -- the arithmetic
  have hτ : (X.d / s ^ 5 * KU + 2 * (1 / s ^ 10) / (X.d / s ^ 5)) / 2 =
      (3 * B / s ^ 4 + 1 / s ^ 5) / X.d := by
    simp only [KU]
    field_simp
    ring
  rw [hτ]
  have e2 : X.d * ((2 * (2 * (M * A) / X.d) + 4 * (K₀ * A / X.d) +
      (2 * m + 2) * ((3 * B / s ^ 4 + 1 / s ^ 5) / X.d)) / m) =
      4 * (M + K₀) * A / m + (2 * m + 2) / m * (3 * B / s ^ 4 + 1 / s ^ 5) := by
    field_simp
    ring
  rw [e2, add_div (8 * (M + K₀) / f)]
  have hAs' : A ≤ s := by nlinarith
  have hp4 : A ≤ s ^ 4 := hAs'.trans (le_self_pow₀ hs1 (by norm_num))
  have hp5 : A ≤ s ^ 5 := hAs'.trans (le_self_pow₀ hs1 (by norm_num))
  refine add_le_add ?_ ?_
  · rw [div_le_div_iff₀ (by positivity) hA0, div_mul_eq_mul_div, le_div_iff₀ hf]
    calc 4 * (M + K₀) * A * A * f = 4 * (M + K₀) * (f * A ^ 2) := by ring
      _ ≤ 4 * (M + K₀) * (2 * m) := by gcongr
      _ = _ := by ring
  · have h2 : (2 * m + 2) / (m : ℝ) ≤ 4 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have h3 : 3 * B / s ^ 4 + 1 / s ^ 5 ≤ 3 * B / A + 1 / A := by gcongr
    calc _ ≤ 4 * (3 * B / A + 1 / A) := by gcongr
      _ = _ := by ring

end TetrominoDeposition.Mix.Comparison
