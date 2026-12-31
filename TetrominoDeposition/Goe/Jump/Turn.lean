/-
Le Chen. The reversible pair moves the first of three steps to the test, and the maxima of the
two long steps are confined. Book, Chapter 18.
-/
module

public import TetrominoDeposition.Goe.Jump.Nested
public import TetrominoDeposition.Goe.Jump.Quiet

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal

namespace TetrominoDeposition.Goe.Jump

/-- A maximizer in the open window gives the maximum on every set of sites that holds the window. -/
lemma confined_top {k : ℝ → ℝ} {H : ℝ → ℝ} (hk : Continuous k) (hH : Continuous H) {M x : ℝ}
    {E : Set ℚ} (h0 : 0 ∈ E) (hE : rats (Ioo (-M) M) ⊆ E) (hx : x ∈ Ioo (-M) M)
    (mx : IsMaxOn (fun x => H x + k x) univ x) :
    top E (pathQ k) (pathQ H) = H x + k x ∧ peak E (pathQ k) (pathQ H) = H x + k x := by
  have : Nonempty E := ⟨⟨0, h0⟩⟩
  have le (q : E) : pathQ H q + pathQ k q ≤ H x + k x := mx (mem_univ ((q : ℚ) : ℝ))
  have bd : BddAbove (range fun q : E => pathQ H q + pathQ k q) :=
    ⟨_, by rintro _ ⟨q, rfl⟩; exact le q⟩
  have p : peak E (pathQ k) (pathQ H) = H x + k x := by
    refine le_antisymm (ciSup_le le) (le_of_forall_lt fun c hc => ?_)
    have o : IsOpen ((fun x => H x + k x) ⁻¹' Ioi c ∩ Ioo (-M) M) :=
      (isOpen_Ioi.preimage (hH.add hk)).inter isOpen_Ioo
    obtain ⟨q, h1, h2⟩ := Rat.denseRange_cast.exists_mem_open o ⟨x, hc, hx⟩
    exact lt_of_lt_of_le h1 (le_ciSup bd ⟨q, hE h2⟩)
  exact ⟨(top_peak h0 bd).trans p, p⟩

lemma full_peak {k : ℝ → ℝ → ℝ} {H : ℝ → ℝ} (hk : Continuous (uncurry k)) (hH : Continuous H)
    (y : ℝ) : fullOutput k H y = peak univ (pathQ fun x => k x y) (pathQ H) := by
  rw [full_eq_rat hk hH y, ratOutput, peak]
  let e : {q : ℚ // (q : ℝ) ∈ (univ : Set ℝ)} ≃ (univ : Set ℚ) :=
    Equiv.subtypeEquivRight fun q => by simp
  exact e.iSup_congr fun q => rfl

lemma peak_comp {α : Type*} [MeasurableSpace α] {U A : α → Path} (hU : Measurable U)
    (hA : Measurable A) (E : Set ℚ) : Measurable fun a => peak E (U a) (A a) :=
  .iSup fun q => ((measurable_pi_apply (q : ℚ)).comp hA).add ((measurable_pi_apply (q : ℚ)).comp hU)

/-- Two bounded functions that agree with high probability. -/
lemma close_integral {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f g : X → ℝ} {C p : ℝ} (hf : Measurable f) (hg : Measurable g) (bf : ∀ x, |f x| ≤ C)
    (bg : ∀ x, |g x| ≤ C) (hp : 0 ≤ p) (h : μ {x | f x ≠ g x} ≤ ENNReal.ofReal p) :
    |∫ x, f x ∂μ - ∫ x, g x ∂μ| ≤ 2 * C * p := by
  have If : Integrable f μ := .of_bound hf.aestronglyMeasurable C (.of_forall bf)
  have Ig : Integrable g μ := .of_bound hg.aestronglyMeasurable C (.of_forall bg)
  have mS : MeasurableSet {x | f x ≠ g x} := (measurableSet_eq_fun hf hg).compl
  have C0 : 0 ≤ C := by
    obtain ⟨x⟩ : Nonempty X := μ.nonempty_of_neZero
    exact (abs_nonneg _).trans (bf x)
  rw [← integral_sub If Ig, ← Real.norm_eq_abs]
  have le : ∀ x, ‖f x - g x‖ ≤ {x | f x ≠ g x}.indicator (fun _ => 2 * C) x := by
    intro x
    by_cases hx : f x = g x
    · rw [hx, sub_self, norm_zero]
      exact indicator_nonneg (fun _ _ => by positivity) _
    · have hx' : x ∈ {x | f x ≠ g x} := hx
      rw [indicator_of_mem hx', Real.norm_eq_abs]
      exact (abs_sub _ _).trans (by linarith [bf x, bg x])
  refine (norm_integral_le_of_norm_le ((integrable_const (2 * C)).indicator mS)
    (.of_forall le)).trans ?_
  rw [integral_indicator_const _ mS, smul_eq_mul, mul_comm]
  gcongr
  exact ENNReal.toReal_le_of_le_ofReal hp h

section One

variable {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω} {Q : Measure S}
  {K : ℝ → Ω → ℝ → ℝ → ℝ} {B : S → ℝ → ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
/-- The maximizers of the long steps lie in the window. -/
lemma confined_order (cf : ConfinedMaxima P K Q B) {Y : ℝ} (hY : 0 ≤ Y) (N : ℕ) :
    ∃ D t₀ : ℝ, 0 ≤ D ∧ 0 < t₀ ∧ ∀ t ∈ Small, t ≤ t₀ → ∀ u y : ℝ, 0 < u → u ≤ 1 → |y| ≤ Y →
      (P.prod Q) {p | ¬ ∃ x ∈ Ioo (-t⁻¹) t⁻¹, IsMaxOn (fun x => B p.2 x + K u p.1 x y) univ x} ≤
        ENNReal.ofReal (D * t ^ N) := by
  obtain ⟨C, k, hC, H⟩ := cf
  obtain ⟨ξ, h1, h2⟩ := level_exists k
  obtain ⟨D, d0, hD⟩ := h2 N
  refine ⟨C * D, 1 / (2 * (Y + C ^ 2) + 1), by positivity, by positivity,
    fun t ht hs u y u0 u1 hy => ?_⟩
  obtain ⟨x1, x2⟩ := h1 t ht
  have big : 2 * (Y + C ^ 2) + 1 ≤ t⁻¹ := by
    rw [le_inv_comm₀ (by positivity) ht.1, ← one_div]
    exact hs
  refine (measure_mono ?_).trans ((H u y (ξ t) u0 u1 x1).trans (ENNReal.ofReal_le_ofReal ?_))
  · intro p hp hq
    have r0 : 0 < u ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos u0 _
    have r1 : u ^ (2 / 3 : ℝ) ≤ 1 := Real.rpow_le_one u0.le u1 (by norm_num)
    obtain ⟨⟨x, hx⟩, -, h3⟩ := hq y ⟨le_rfl, by linarith⟩
    refine hp ⟨x, ?_, hx⟩
    have k0 : 0 ≤ ξ t ^ k := by positivity
    have a1 : C * u ^ (2 / 3 : ℝ) * ξ t ^ k ≤ C * ξ t ^ k := by
      calc _ ≤ C * 1 * ξ t ^ k := by gcongr
        _ = _ := by ring
    have a2 := abs_le.1 ((h3 x hx).trans a1)
    have a3 := abs_le.1 hy
    have a4 : C * ξ t ^ k ≤ t⁻¹ / 4 + C ^ 2 := by nlinarith [sq_nonneg (ξ t ^ k / 2 - C)]
    constructor <;> linarith [a2.1, a2.2, a3.1, a3.2]
  · calc C * Real.exp (-ξ t) ≤ C * (D * t ^ N) := by gcongr; exact hD t ht
      _ = _ := by ring

end One

section Three

variable {Ω₁ Ω₂ Ω S : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Ω]
  [MeasurableSpace S] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {P : Measure Ω} {Q : Measure S}
  [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] [IsProbabilityMeasure P]
  [IsProbabilityMeasure Q] {K₁ : ℝ → Ω₁ → ℝ → ℝ → ℝ} {K₂ : ℝ → Ω₂ → ℝ → ℝ → ℝ}
  {K : ℝ → Ω → ℝ → ℝ → ℝ} {B : S → ℝ → ℝ}

/-- **The reversible pair.** The step K₂ moves from the input to the test. -/
theorem reverse_turn (hB : TwoSidedMotion Q B) (ev₁ : ShortEvolution P₁ K₁ Q B)
    (ev : ShortEvolution P K Q B) (ev₂ : ShortEvolution P₂ K₂ Q B) (rp : ReversiblePair P₂ K₂ Q B)
    {τ h s : ℝ} (t0 : 0 < τ) (t1 : τ ≤ 1) (h0 : 0 < h) (h1 : h ≤ 1) (s0 : 0 < s) (s1 : s ≤ 1)
    {ψ : ℝ → ℝ} {m : ℕ} {φ : (Fin m → ℝ) → ℝ} (cψ : Continuous ψ) (cφ : Continuous φ)
    (y : Fin m → ℝ) :
    ∫ z : (Ω₁ × Ω) × (Ω₂ × S), pairing ψ φ (last (kerQ (K₁ τ z.1.1)) (kerQ (K h z.1.2))
        (kerQ (K₂ s z.2.1)) (pathQ (B z.2.2))) (fun i => B z.2.2 (y i))
        ∂(P₁.prod P).prod (P₂.prod Q) =
      ∫ z : (Ω₁ × Ω) × (Ω₂ × S), pairing ψ φ (top univ (pathQ fun x => K₁ τ z.1.1 x 0)
        (act univ 0 (kerQ (K h z.1.2)) (pathQ (B z.2.2))))
        (fun i => reverseInput (K₂ s z.2.1) (B z.2.2) (y i)) ∂(P₁.prod P).prod (P₂.prod Q) := by
  have m₁ : Measurable fun ω => kerQ (K₁ τ ω) := kerQ_meas.comp (ev₁.kernel.measurable τ t0 t1)
  have mm : Measurable fun ω => kerQ (K h ω) := kerQ_meas.comp (ev.kernel.measurable h h0 h1)
  let F : (Ω₁ × Ω) × ((ℝ → ℝ) × (ℝ → ℝ)) → ℝ := fun z => pairing ψ φ
    (act univ 0 (kerQ (K₁ τ z.1.1)) (act univ 0 (kerQ (K h z.1.2)) (pathQ z.2.2)) 0)
    (fun i => z.2.1 (y i))
  have mF : Measurable F := by
    refine (pairing_meas cψ cφ).comp (Measurable.prodMk ?_ (measurable_pi_iff.2 fun i =>
      (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)))
    exact (measurable_pi_apply 0).comp (act_comp (m₁.comp (measurable_fst.comp measurable_fst))
      (act_comp (mm.comp (measurable_snd.comp measurable_fst))
        (pathQ_meas.comp (measurable_snd.comp measurable_snd)) _ _) _ _)
  have r := rp s s0 s1
  have idd : IdentDistrib (Prod.map (id : Ω₁ × Ω → Ω₁ × Ω)
      (fun p : Ω₂ × S => (B p.2, fullOutput (K₂ s p.1) (B p.2))))
      (Prod.map (id : Ω₁ × Ω → Ω₁ × Ω) (fun p : Ω₂ × S =>
        (fun x => reverseInput (K₂ s p.1) (B p.2) x - reverseInput (K₂ s p.1) (B p.2) 0,
          fun y => B p.2 y - reverseInput (K₂ s p.1) (B p.2) 0)))
      ((P₁.prod P).prod (P₂.prod Q)) ((P₁.prod P).prod (P₂.prod Q)) := by
    refine ⟨measurable_id.aemeasurable.prodMap r.aemeasurable_fst,
      measurable_id.aemeasurable.prodMap r.aemeasurable_snd, ?_⟩
    rw [← Measure.map_prod_map_of_aemeasurable _ _ measurable_id.aemeasurable r.aemeasurable_fst,
      ← Measure.map_prod_map_of_aemeasurable _ _ measurable_id.aemeasurable r.aemeasurable_snd,
      r.map_eq]
  have eq := (idd.comp mF).integral_eq
  refine Eq.trans (integral_congr_ae ?_) (eq.trans (integral_congr_ae (.of_forall fun z => ?_)))
  · have a1 : ∀ᵐ p : Ω₂ × S ∂P₂.prod Q, ∀ q : ℚ,
        BddAbove (range fun r : ℚ => B p.2 r + K₂ s p.1 r q) := by
      filter_upwards [ev₂.output s 0 s0 s1 (by simp)] with p hp q
      refine (hp.1 q).mono ?_
      rintro _ ⟨r, rfl⟩
      exact ⟨r, by simp⟩
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae a1] with z hz
    have e : act univ 0 (kerQ (K₂ s z.2.1)) (pathQ (B z.2.2)) =
        pathQ (fullOutput (K₂ s z.2.1) (B z.2.2)) := funext fun q =>
      act_full (ev₂.kernel.continuous s s0 s1 _) (hB.continuous _) (hz q)
    simp only [last, e, F, comp_apply, Prod.map, id]
  · have e1 := act_shift univ 0 (kerQ (K h z.1.2)) (pathQ (B z.2.2))
      (-reverseInput (K₂ s z.2.1) (B z.2.2) 0)
    have e2 := congrFun (act_shift univ 0 (kerQ (K₁ τ z.1.1))
      (act univ 0 (kerQ (K h z.1.2)) (pathQ (B z.2.2)))
      (-reverseInput (K₂ s z.2.1) (B z.2.2) 0)) 0
    have e3 : (pathQ fun y => B z.2.2 y - reverseInput (K₂ s z.2.1) (B z.2.2) 0) =
        fun q => pathQ (B z.2.2) q + -reverseInput (K₂ s z.2.1) (B z.2.2) 0 :=
      funext fun q => sub_eq_add_neg _ _
    change pairing ψ φ (act univ 0 (kerQ (K₁ τ z.1.1)) (act univ 0 (kerQ (K h z.1.2))
      (pathQ fun y => B z.2.2 y - reverseInput (K₂ s z.2.1) (B z.2.2) 0)) 0)
      (fun i => reverseInput (K₂ s z.2.1) (B z.2.2) (y i) -
        reverseInput (K₂ s z.2.1) (B z.2.2) 0) = _
    rw [e3, e1, e2]
    simp only [sub_eq_add_neg]
    rw [pairing_shift]
    simp only [top, act, kerQ, pathQ, Rat.cast_zero]

end Three

end TetrominoDeposition.Goe.Jump
