/-
Le Chen. The two long steps read only the sites of the window, up to an error of any order.
Book, Chapter 18.
-/
module

public import TetrominoDeposition.Goe.Jump.Turn

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal

namespace TetrominoDeposition.Goe.Jump

variable {Ω₁ Ω₂ Ω S : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Ω]
  [MeasurableSpace S] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {P : Measure Ω} {Q : Measure S}
  [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] [IsProbabilityMeasure P]
  [IsProbabilityMeasure Q] {K₁ : ℝ → Ω₁ → ℝ → ℝ → ℝ} {K₂ : ℝ → Ω₂ → ℝ → ℝ → ℝ}
  {K : ℝ → Ω → ℝ → ℝ → ℝ} {B : S → ℝ → ℝ}

lemma slice_meas {X : Type*} [MeasurableSpace X] {k : X → ℝ → ℝ → ℝ} (mk : Measurable k) (y : ℝ) :
    Measurable (fun a => (pathQ (k a y) : Path)) ∧
      Measurable fun a => (pathQ fun x => k a x y : Path) :=
  ⟨pathQ_meas.comp ((measurable_pi_apply y).comp mk), measurable_pi_iff.2 fun q =>
    (measurable_pi_apply y).comp ((measurable_pi_apply (q : ℝ)).comp mk)⟩

lemma zero_inner {t : ℝ} (ht : t ∈ Small) : 0 ∈ inner t⁻¹ ∧ 0 ∈ outer t⁻¹ := by
  have := inv_pos.2 ht.1
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> rw [Rat.cast_zero] <;> linarith

/-- The probability that the step K₁ reads a site out of the window. -/
lemma forward_window (hB : TwoSidedMotion Q B) (ev₁ : ShortEvolution P₁ K₁ Q B)
    (ev : ShortEvolution P K Q B) {τ h : ℝ} (t0 : 0 < τ) (t1 : τ ≤ 1) (h0 : 0 < h) (h1 : h ≤ 1)
    {t p : ℝ} (ht : t ∈ Small) (H : (P₁.prod Q) {p | ¬ ∃ x ∈ Ioo (-t⁻¹) t⁻¹,
      IsMaxOn (fun x => B p.2 x + K₁ τ p.1 x 0) univ x} ≤ ENNReal.ofReal p) :
    ((P₁.prod P).prod (P₂.prod Q)) {z : (Ω₁ × Ω) × (Ω₂ × S) |
      top univ (pathQ fun x => K₁ τ z.1.1 x 0) (act univ 0 (kerQ (K h z.1.2)) (pathQ (B z.2.2))) ≠
      top (inner t⁻¹) (pathQ fun x => K₁ τ z.1.1 x 0)
        (act univ 0 (kerQ (K h z.1.2)) (pathQ (B z.2.2)))} ≤ ENNReal.ofReal p := by
  have mU := (slice_meas (ev₁.kernel.measurable τ t0 t1) 0).2
  let D : Set (Ω₁ × Path) := {x | top univ (pathQ fun y => K₁ τ x.1 y 0) x.2 =
    top (inner t⁻¹) (pathQ fun y => K₁ τ x.1 y 0) x.2}
  have mD : MeasurableSet D := measurableSet_eq_fun
    (top_comp (mU.comp measurable_fst) measurable_snd _)
    (top_comp (mU.comp measurable_fst) measurable_snd _)
  have tr := still_transfer hB ev h0 h1 P₁ mD fun x G c hG => by
    change top _ _ _ = top _ _ _
    rw [top_shift, top_shift]
    exact congrArg (· + c) hG
  have mp : MeasurePreserving (fun z : (Ω₁ × Ω) × (Ω₂ × S) => (z.1.1, (z.1.2, z.2.2)))
      ((P₁.prod P).prod (P₂.prod Q)) (P₁.prod (P.prod Q)) :=
    (measurePreserving_prodAssoc P₁ P Q).comp
      ((MeasurePreserving.id (P₁.prod P)).prod measurePreserving_snd)
  have mm : Measurable fun ω => kerQ (K h ω) := kerQ_meas.comp (ev.kernel.measurable h h0 h1)
  have mB : Measurable fun σ => pathQ (B σ) := pathQ_meas.comp hB.measurable
  have mS : MeasurableSet {p : Ω₁ × (Ω × S) |
      (p.1, act univ 0 (kerQ (K h p.2.1)) (pathQ (B p.2.2))) ∉ D} :=
    (measurable_fst.prodMk (act_comp (mm.comp (measurable_fst.comp measurable_snd))
      (mB.comp (measurable_snd.comp measurable_snd)) _ _)) mD.compl
  have e := mp.measure_preimage mS.nullMeasurableSet
  refine le_trans (le_of_eq e) (tr.le.trans (le_trans (measure_mono ?_) H))
  rintro p hp ⟨x, hx, mx⟩
  refine hp ?_
  have c1 : Continuous fun x => K₁ τ p.1 x 0 :=
    (ev₁.kernel.continuous τ t0 t1 p.1).comp (by fun_prop : Continuous fun x : ℝ => (x, (0 : ℝ)))
  exact (confined_top c1 (hB.continuous p.2) (mem_univ _) (subset_univ _) hx mx).1.trans
    (confined_top c1 (hB.continuous p.2) (zero_inner ht).1
      (fun q hq => ⟨hq.1.le, hq.2.le⟩) hx mx).1.symm

omit [IsProbabilityMeasure P₂] in
/-- The probability that the step K₂ reads a site out of the window. -/
lemma reverse_window (hB : TwoSidedMotion Q B) (ev₂ : ShortEvolution P₂ K₂ Q B) {s : ℝ}
    (s0 : 0 < s) (s1 : s ≤ 1) {t p y : ℝ} (ht : t ∈ Small)
    (H : (P₂.prod Q) {p | ¬ ∃ x ∈ Ioo (-t⁻¹) t⁻¹,
      IsMaxOn (fun x => B p.2 x + transposed K₂ s p.1 x y) univ x} ≤ ENNReal.ofReal p) :
    (P₂.prod Q) {p : Ω₂ × S | peak univ (pathQ (K₂ s p.1 y)) (fun q => -pathQ (B p.2) q) ≠
      top (outer t⁻¹) (pathQ (K₂ s p.1 y)) (fun q => -pathQ (B p.2) q)} ≤ ENNReal.ofReal p := by
  have mV := (slice_meas (ev₂.kernel.measurable s s0 s1) y).1
  let D : Set (Ω₂ × (ℝ → ℝ)) := {x | peak univ (pathQ (K₂ s x.1 y)) (pathQ x.2) ≠
    top (outer t⁻¹) (pathQ (K₂ s x.1 y)) (pathQ x.2)}
  have mD : MeasurableSet D := (measurableSet_eq_fun
    (peak_comp (mV.comp measurable_fst) (pathQ_meas.comp measurable_snd) _)
    (top_comp (mV.comp measurable_fst) (pathQ_meas.comp measurable_snd) _)).compl
  have r := motion_unique (motion_neg hB) hB
  have idd : IdentDistrib (Prod.map (id : Ω₂ → Ω₂) fun σ x => -B σ x)
      (Prod.map (id : Ω₂ → Ω₂) B) (P₂.prod Q) (P₂.prod Q) := by
    refine ⟨measurable_id.aemeasurable.prodMap r.aemeasurable_fst,
      measurable_id.aemeasurable.prodMap r.aemeasurable_snd, ?_⟩
    rw [← Measure.map_prod_map_of_aemeasurable _ _ measurable_id.aemeasurable r.aemeasurable_fst,
      ← Measure.map_prod_map_of_aemeasurable _ _ measurable_id.aemeasurable r.aemeasurable_snd,
      r.map_eq]
  have e := idd.measure_mem_eq mD
  refine le_trans (le_of_eq e) (le_trans (measure_mono ?_) H)
  rintro p hp ⟨x, hx, mx⟩
  refine hp ?_
  have c1 : Continuous fun x => K₂ s p.1 y x :=
    (ev₂.kernel.continuous s s0 s1 p.1).comp (by fun_prop : Continuous fun x : ℝ => (y, x))
  have i0 := inv_pos.2 ht.1
  exact (confined_top c1 (hB.continuous p.2) (mem_univ _) (subset_univ _) hx mx).2.trans
    (confined_top c1 (hB.continuous p.2) (zero_inner ht).2
      (fun q hq => ⟨by linarith [hq.1], by linarith [hq.2]⟩) hx mx).1.symm

/-- **The window.** -/
theorem window_order (hB : TwoSidedMotion Q B) (ev₁ : ShortEvolution P₁ K₁ Q B)
    (ev : ShortEvolution P K Q B) (ev₂ : ShortEvolution P₂ K₂ Q B)
    (cf₁ : ConfinedMaxima P₁ K₁ Q B) (cf₂ : ConfinedMaxima P₂ (transposed K₂) Q B)
    {ψ : ℝ → ℝ} {m : ℕ} {φ : (Fin m → ℝ) → ℝ} {C : ℝ} (T : Tests ψ φ C) {Y : ℝ} (hY : 0 ≤ Y)
    (N : ℕ) : ∃ D t₀ : ℝ, 0 ≤ D ∧ 0 < t₀ ∧ ∀ t ∈ Small, t ≤ t₀ → ∀ τ h s : ℝ, 0 < τ → τ ≤ 1 →
      0 < h → h ≤ 1 → 0 < s → s ≤ 1 → ∀ y : Fin m → ℝ, (∀ i, |y i| ≤ Y) →
      |∫ z : (Ω₁ × Ω) × (Ω₂ × S), pairing ψ φ (top univ (pathQ fun x => K₁ τ z.1.1 x 0)
          (act univ 0 (kerQ (K h z.1.2)) (pathQ (B z.2.2))))
          (fun i => reverseInput (K₂ s z.2.1) (B z.2.2) (y i)) ∂(P₁.prod P).prod (P₂.prod Q) -
        ∫ z : (Ω₁ × Ω) × (Ω₂ × S), duo ψ φ (inner t⁻¹) (outer t⁻¹)
          (pathQ fun x => K₁ τ z.1.1 x 0) (fun i => pathQ (K₂ s z.2.1 (y i))) (pathQ (B z.2.2))
          (act univ 0 (kerQ (K h z.1.2)) (pathQ (B z.2.2))) ∂(P₁.prod P).prod (P₂.prod Q)| ≤
        D * t ^ N := by
  obtain ⟨D₁, t₁, d₁, p₁, H₁⟩ := confined_order cf₁ (le_refl (0 : ℝ)) N
  obtain ⟨D₂, t₂, d₂, p₂, H₂⟩ := confined_order cf₂ hY N
  have C0 := T.pos
  refine ⟨2 * C * (D₁ + m * D₂), min t₁ t₂, by positivity, lt_min p₁ p₂,
    fun t ht hs τ h s t0 t1 h0 h1 s0 s1 y hy => ?_⟩
  have tN : 0 < t ^ N := pow_pos ht.1 _
  have w₁ := forward_window (P₂ := P₂) hB ev₁ ev t0 t1 h0 h1 ht
    (H₁ t ht (hs.trans (min_le_left _ _)) τ 0 t0 t1 (by simp))
  have w₂ (i) := reverse_window hB ev₂ s0 s1 ht
    (H₂ t ht (hs.trans (min_le_right _ _)) s (y i) s0 s1 (hy i))
  have mU := (slice_meas (ev₁.kernel.measurable τ t0 t1) 0).2
  have mV (i) := (slice_meas (ev₂.kernel.measurable s s0 s1) (y i)).1
  have mm : Measurable fun ω => kerQ (K h ω) := kerQ_meas.comp (ev.kernel.measurable h h0 h1)
  have mB : Measurable fun σ => pathQ (B σ) := pathQ_meas.comp hB.measurable
  have mB' : Measurable fun z : (Ω₁ × Ω) × (Ω₂ × S) => pathQ (B z.2.2) :=
    mB.comp (measurable_snd.comp measurable_snd)
  have mU' : Measurable fun z : (Ω₁ × Ω) × (Ω₂ × S) => (pathQ fun x => K₁ τ z.1.1 x 0 : Path) :=
    mU.comp (measurable_fst.comp measurable_fst)
  have mV' (i) : Measurable fun z : (Ω₁ × Ω) × (Ω₂ × S) => (pathQ (K₂ s z.2.1 (y i)) : Path) :=
    (mV i).comp (measurable_fst.comp measurable_snd)
  have mA : Measurable fun z : (Ω₁ × Ω) × (Ω₂ × S) =>
      act univ 0 (kerQ (K h z.1.2)) (pathQ (B z.2.2)) :=
    act_comp (mm.comp (measurable_snd.comp measurable_fst)) mB' _ _
  let f : (Ω₁ × Ω) × (Ω₂ × S) → ℝ := fun z => pairing ψ φ
    (top univ (pathQ fun x => K₁ τ z.1.1 x 0) (act univ 0 (kerQ (K h z.1.2)) (pathQ (B z.2.2))))
    (fun i => -peak univ (pathQ (K₂ s z.2.1 (y i))) (fun q => -pathQ (B z.2.2) q))
  have mf : Measurable f := (pairing_meas T.cψ T.cφ).comp ((top_comp mU' mA _).prodMk
    (measurable_pi_iff.2 fun i => (peak_comp (mV' i) (neg_meas.comp mB') _).neg))
  have ef (z : (Ω₁ × Ω) × (Ω₂ × S)) : pairing ψ φ (top univ (pathQ fun x => K₁ τ z.1.1 x 0)
      (act univ 0 (kerQ (K h z.1.2)) (pathQ (B z.2.2))))
      (fun i => reverseInput (K₂ s z.2.1) (B z.2.2) (y i)) = f z := by
    simp only [f]
    congr 1
    ext i
    have c : Continuous (uncurry fun a b => K₂ s z.2.1 b a) :=
      (ev₂.kernel.continuous s s0 s1 z.2.1).comp continuous_swap
    rw [reverse_eq, full_peak (H := fun y => -B z.2.2 y) c (hB.continuous _).neg]
    rfl
  simp only [ef]
  refine (close_integral mf (duo_comp T.cψ T.cφ mU' mV' mB' mA) (fun z => T.bound _ _)
    (fun z => T.bound _ _) (p := (D₁ + m * D₂) * t ^ N) (by positivity) ?_).trans
    (le_of_eq (by ring))
  let E : Fin m → Set (Ω₂ × S) := fun i => {p | peak univ (pathQ (K₂ s p.1 (y i)))
    (fun q => -pathQ (B p.2) q) ≠
      top (outer t⁻¹) (pathQ (K₂ s p.1 (y i))) (fun q => -pathQ (B p.2) q)}
  have mE (i) : MeasurableSet (E i) := (measurableSet_eq_fun
    (peak_comp ((mV i).comp measurable_fst) (neg_meas.comp (mB.comp measurable_snd)) _)
    (top_comp ((mV i).comp measurable_fst) (neg_meas.comp (mB.comp measurable_snd)) _)).compl
  have w₂' (i) : ((P₁.prod P).prod (P₂.prod Q)) (Prod.snd ⁻¹' E i) ≤
      ENNReal.ofReal (D₂ * t ^ N) := by
    rw [measurePreserving_snd.measure_preimage (mE i).nullMeasurableSet]
    exact w₂ i
  refine (measure_mono (t := {z : (Ω₁ × Ω) × (Ω₂ × S) |
      top univ (pathQ fun x => K₁ τ z.1.1 x 0) (act univ 0 (kerQ (K h z.1.2)) (pathQ (B z.2.2))) ≠
      top (inner t⁻¹) (pathQ fun x => K₁ τ z.1.1 x 0)
        (act univ 0 (kerQ (K h z.1.2)) (pathQ (B z.2.2)))} ∪ ⋃ i, Prod.snd ⁻¹' E i) ?_).trans ?_
  · intro z hz
    by_contra hn
    simp only [mem_union, mem_iUnion, not_or, not_exists, mem_ofPred_eq, not_not, E,
      mem_preimage] at hn
    refine hz ?_
    simp only [f, duo, hn.1, hn.2]
  · refine (measure_union_le _ _).trans ?_
    calc _ ≤ ENNReal.ofReal (D₁ * t ^ N) + ∑ _i : Fin m, ENNReal.ofReal (D₂ * t ^ N) :=
          add_le_add w₁ ((measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun i _ => w₂' i))
      _ = ENNReal.ofReal ((D₁ + m * D₂) * t ^ N) := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity,
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

end TetrominoDeposition.Goe.Jump
