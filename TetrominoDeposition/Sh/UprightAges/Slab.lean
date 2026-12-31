/-
Le Chen. T:sh-order, I16. The scale, the two tails and the signed paths of L:sh-i9 in the
form of the slab units W4 to W8 at reward 3/4. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightAges.Extend
public import TetrominoDeposition.Sh.UprightAges.Field
public import TetrominoDeposition.Sh.ResponseTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace TetrominoDeposition.Sh.Upright.Age

open Graphical Cell Endgame

section Scale

variable {g b : ℝ → ℝ}

lemma root_bound (h : PhysicalScaleProps g b) {t : ℝ} (ht : 1 ≤ t) : b t ≤ b 1 * √t := by
  obtain ⟨pos, -, -, -, -, ratio⟩ := h
  have a := (div_le_iff₀ (pos 1 one_pos)).1 (ratio 1 t one_pos ht)
  rwa [div_one, mul_comm] at a

lemma slab_scale (h : PhysicalScaleProps g b) : ∃ T : ℝ, 1 ≤ T ∧ ∀ t₀ : ℝ, T ≤ t₀ →
    SlabScale b 2 t₀ := by
  obtain ⟨pos, -, mono, lim, -, ratio⟩ := id h
  obtain ⟨T, hT⟩ := eventually_atTop.1 (lim.eventually_ge_atTop 1)
  refine ⟨max (max T 1) (b 1 ^ 2), (le_max_right _ _).trans (le_max_left _ _), ?_⟩
  intro t₀ h0 t ht
  have t1 : (1 : ℝ) ≤ t := ((le_max_right _ _).trans (le_max_left _ _)).trans (h0.trans ht)
  have tT : T ≤ (t : ℝ) := ((le_max_left _ _).trans (le_max_left _ _)).trans (h0.trans ht)
  have tb : b 1 ^ 2 ≤ (t : ℝ) := (le_max_right _ _).trans (h0.trans ht)
  have p := pos t (by linarith)
  refine ⟨hT t tT, ?_, hT _ (by linarith), ?_⟩
  · have a := root_bound h t1
    have c : b 1 ≤ √(t : ℝ) := Real.le_sqrt_of_sq_le tb
    calc b t ≤ b 1 * √(t : ℝ) := a
      _ ≤ √(t : ℝ) * √(t : ℝ) := by gcongr
      _ = t := Real.mul_self_sqrt (by linarith)
  · have a := (div_le_iff₀ p).1 (ratio t (2 * t) (by linarith) (by linarith))
    refine a.trans (mul_le_mul_of_nonneg_right ?_ p.le)
    rw [mul_div_assoc, div_self (by linarith), mul_one]
    exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩

/-- The first clause of `Preliminary` gives a lower power. -/
lemma lower_power {a c t₀ : ℝ} (ha : 0 < a) (hc : 0 < c) (h0 : 1 ≤ t₀)
    (pos : ∀ t, 0 < t → 0 < b t)
    (h : ∀ s t : ℝ, t₀ ≤ s → s ≤ t → c * (t / s) ^ a ≤ b t / b s) :
    ∃ a c t₀ : ℝ, 0 < a ∧ 0 < c ∧ ∀ t, t₀ ≤ t → c * t ^ a ≤ b t := by
  have p : 0 < t₀ := by linarith
  have q := pos t₀ p
  refine ⟨a, c * b t₀ / t₀ ^ a, t₀, ha, by positivity, fun t ht => ?_⟩
  have e := (le_div_iff₀ q).1 (h t₀ t le_rfl ht)
  rw [Real.div_rpow (by linarith) p.le] at e
  calc c * b t₀ / t₀ ^ a * t ^ a = c * (t ^ a / t₀ ^ a) * b t₀ := by ring
    _ ≤ b t := e

end Scale

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {v C c t₀ t₁ : ℝ} {b : ℝ → ℝ}

/-- An excess of the later clocks at the output time s is one of all clocks at a + s. -/
lemma excess_later {n : Counts} (hn : good n) {a s : Time} {y : ℤ} {β z : ℝ}
    (h : excess (3/4) v (laterCounts a n) s y β z) :
    ∃ r : Time, r ≤ a + s ∧ ∃ (x : ℤ) (q : ℝ), best (3/4) n full r (a + s) x y = ↑q ∧
      z * β < q - (((a + s : Time) : ℝ) - r) * v + |(x : ℝ) - y| / (2 * β) := by
  obtain ⟨r, hr, x, q, hq, hz⟩ := h
  refine ⟨a + r, add_le_add_right hr a, x, q, ?_, ?_⟩
  · exact (((slabPaths.2.2.2.2.2.2.1 (3/4) (by norm_num) n hn full a).2.1 r s x y hr).trans hq)
  · push_cast
    rw [add_sub_add_left_eq_sub]
    exact hz

/-- The tails of I9a at the horizon 2t, for a fixed output at any time s ≤ 2t. The clocks are
extended by the time 2t - s, so that the output time becomes 2t. -/
theorem slab_tails (hN : Clocks P N) (h0 : t₀ ≤ t₁)
    (h : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ T : Time, t₀ ≤ (T : ℝ) → ∀ z : ℝ, 1 ≤ z →
        (∀ J : Set ℤ, (∀ i ∈ J, ∀ j ∈ J, |(i : ℝ) - j| ≤ 2 * (b T) ^ 2) →
          P.real {ω | ∃ s : Time, s ≤ T ∧ ∃ y ∈ J, ∃ (x : ℤ) (q : ℝ),
            best (3/4) (N ω) full s T x y = ↑q ∧
            z * b T < q - ((T : ℝ) - s) * v + |(x : ℝ) - y| / (2 * b T)} ≤
              C * Real.exp (-(c * z))) ∧
        ∀ r : Time, r ≤ T →
          P.real {ω | z * b T < (r : ℝ) * v - field N r 0 0 ω} ≤ C * Real.exp (-(c * z))) :
    SlabTails (3/4) v b C c t₁ P N := by
  intro t ht s hs y z hz
  have e : ((2 * (t : Time) : Time) : ℝ) = 2 * t := by simp
  have t0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hT : t₀ ≤ ((2 * (t : Time) : Time) : ℝ) := by rw [e]; linarith
  constructor
  · let a : Time := 2 * (t : Time) - s
    have as : a + s = 2 * (t : Time) := tsub_add_cancel_of_le hs
    have hJ := join_clocks hN a
    have up := (h _ _ _ hJ _ hT z hz).1 {y} (by
      rintro i rfl j rfl
      rw [sub_self, abs_zero]
      positivity)
    simp only [e] at up
    refine le_trans ?_ up
    set E := {ω | excess (3/4) v (N ω) s y (b (2 * t)) z}
    have pr : (P.prod P).real (univ ×ˢ E) = P.real E := by
      rw [measureReal_def, Measure.prod_prod, measure_univ, one_mul, measureReal_def]
    rw [← pr]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hN.2.1, (depth_and_good hJ).2]
      with p hp hg hE
    have hE : excess (3/4) v (N p.2) s y (b (2 * t)) z := hE.2
    rw [← join_later (fun i => (hp i).1) a (N p.1)] at hE
    obtain ⟨r, hr, x, q, hq, hz⟩ := excess_later hg hE
    rw [as] at hr hq hz
    rw [e] at hz
    exact ⟨r, hr, y, rfl, x, q, hq, hz⟩
  · have hy := Transfer.translated_clocks hN y
    have low := (h _ _ _ hy _ hT z hz).2 s hs
    rw [e] at low
    refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) low
    filter_upwards [field_flat hy, flat_moved hN y] with ω h1 h2 hz
    rw [h1, h2, zero_add]
    exact hz

/-- The two choices of I9b are the directions of W6. The coin is not read. -/
theorem directions (hN : Clocks P N)
    (h : ∀ t : Time, t₀ ≤ (t : ℝ) → ∃ choose : Bool → Counts → List ℤ,
      (∀ d w, MeasurableSet {n | choose d n = w}) ∧
        let word := fun d ω => choose d (fun i r => N ω i (min r t))
        let Z := fun d ω => (word d ω).sum
        let Q := fun d ω => reward (3/4) (word d ω)
        (∀ᵐ ω ∂P, ∀ d, moves (3/4) (N ω) full 0 0 (Ioc 0 t)
          (word d ω) (Z d ω) (Q d ω)) ∧
        (∀ d, Integrable (fun ω => (Z d ω : ℝ)) P) ∧
        c * (b t) ^ 2 ≤ (∫ ω, (Z true ω : ℝ) ∂P) ∧
        (∫ ω, (Z false ω : ℝ) ∂P) ≤ -(c * (b t) ^ 2) ∧
        ∀ d,
          let f := fun ω => Real.exp (c * (|(Z d ω : ℝ)| / (b t) ^ 2 +
            max ((t : ℝ) * v - Q d ω) 0 / b t))
          Integrable f P ∧ (∫ ω, f ω ∂P) ≤ C) :
    SlabDirections (3/4) v b C c t₀ P N := by
  intro t ht
  obtain ⟨choose, meas, path, int, pos, neg, ex⟩ := h t (by simpa using ht)
  simp only [NNReal.coe_natCast] at pos neg ex
  let word := fun (τ : Bool) (ω : Ω) => choose τ (fun i r => N ω i (min r t))
  have ms : Measurable fun ω => (fun i r => N ω i (min r t) : Counts) :=
    Measurable.of_eval fun i => Measurable.of_eval fun r =>
      (measurable_pi_apply _).comp ((measurable_pi_apply i).comp hN.1)
  have mw {E : Type} [MeasurableSpace E] (τ : Bool) (f : List ℤ → E) :
      Measurable fun p : Ω × Bool => f (word τ p.1) := by
    let _ : MeasurableSpace (List ℤ) := ⊤
    have a : Measurable (choose τ) := measurable_to_countable' fun w => meas τ w
    exact (measurable_from_top (f := f)).comp ((a.comp ms).comp measurable_fst)
  have fst : HasLaw Prod.fst P
      (P.prod (bernoulliMeasure true false unitInterval.half)) := measurePreserving_fst.hasLaw
  refine ⟨fun τ p => (word τ p.1).sum, fun τ p => reward (3/4) (word τ p.1),
    fun τ => ⟨(mw τ List.sum).aemeasurable, (mw τ (reward (3/4))).aemeasurable⟩, ?_,
    fun τ => ⟨fst.integrable_comp (int τ), ?_, ?_⟩⟩
  · have both := path.and (depth_and_good hN).2
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae both] with p hp τ
    have e := (((pathMaxima (3/4) (by norm_num)).2 (N p.1) hp.2 full).2 0 t zero_le 0).2.2.1
      (word τ p.1).sum
    have q : reward (3/4) (word τ p.1) ∈
        valuesAt (3/4) (N p.1) full 0 t (word τ p.1).sum 0 := ⟨word τ p.1, hp.1 τ⟩
    cases a : best (3/4) (N p.1) full 0 t (word τ p.1).sum 0 with
    | bot => exact absurd (e.1.1 a) (Set.ne_empty_iff_nonempty.2 ⟨_, q⟩)
    | coe u => exact WithBot.coe_le_coe.2 (((e.2.1 u).1 a).2 q)
  · have i := fst.integral_comp (int τ).aestronglyMeasurable
    have i : (∫ p, ((word τ p.1).sum : ℝ) ∂P.prod (bernoulliMeasure true false
        unitInterval.half)) = ∫ ω, ((word τ ω).sum : ℝ) ∂P := i
    rw [i]
    cases τ
    · simp only [Bool.false_eq_true, ite_false, neg_one_mul]
      exact le_neg_of_le_neg neg
    · simp only [ite_true, one_mul]
      exact pos
  · obtain ⟨h1, h2⟩ := ex τ
    exact ⟨fst.integrable_comp h1, (fst.integral_comp h1.aestronglyMeasurable).trans_le h2⟩

end TetrominoDeposition.Sh.Upright.Age
