/-
Le Chen. T:line-variance (c), L:jar-law, Steps 2 to 4. The factor 4 and the stop price
in every box, then on the line by eventual equality of the decisions and Fatou's lemma. Book,
Chapter 13.
-/
module

public import TetrominoDeposition.EveryJar.Stopped.Cost
public import TetrominoDeposition.EveryJar.Stopped.Removal
public import TetrominoDeposition.Cell.PriceFibres

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.EveryJar

open Graphical Cell Cell.Retention Ancestry

variable {μ : Measure Mark} [IsProbabilityMeasure μ] {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts} {B : Ω → Marks}

omit [IsProbabilityMeasure μ] in
lemma jarBox_readers (h : Inputs μ P N B) (Λ : Finset ℤ) (δ : unitInterval) (T : Time) :
    let Q := P.prod (fieldLaw δ)
    AEMeasurable (fun p : Ω × TrialField =>
      jarChanged δ T (N p.1, B p.1) (readBox Λ 0 T (N p.1)) p.2) Q ∧
    AEMeasurable (fun p : Ω × TrialField =>
      jarStopped δ T (N p.1, B p.1) (readBox Λ 0 T (N p.1)) p.2) Q := by
  intro Q
  have hg := jarTrial_good h δ
  constructor
  · refine ((jarSelect_meas Λ T (jarReadChanged_meas δ T)).comp
      (jarTrial_meas h)).aemeasurable.congr ?_
    filter_upwards [hg] with p hp
    exact (jarRead_box (X := (N p.1, B p.1)) hp Λ T δ p.2).1
  · refine ((jarSelect_meas Λ T (jarReadStopped_meas δ T)).comp
      (jarTrial_meas h)).aemeasurable.congr ?_
    filter_upwards [hg] with p hp
    exact (jarRead_box (X := (N p.1, B p.1)) hp Λ T δ p.2).2.1

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
lemma jarHistory_aemeas (h : Inputs μ P N B) (δ : unitInterval) {K : Ω × TrialField → Bits}
    (hK : AEMeasurable K (P.prod (fieldLaw δ))) :
    AEMeasurable (fun p => jarMasked (N p.1, B p.1) (K p) true) (P.prod (fieldLaw δ)) :=
  (jarMaskReaders true).comp_aemeasurable
    (((h.1.1.prodMk h.2.1).comp measurable_fst).aemeasurable.prodMk hK)

/-- The finite box: a bounded test costs a factor 4, and a stop costs 192 δ² T. -/
lemma jarBox_law (h : Inputs μ P N B) (Λ : Finset ℤ) (δ : unitInterval) (T : Time)
    {F : JarHistory → ℝ} {m : ℝ} (mf : Measurable F) (hf : ∀ X, 0 ≤ F X ∧ F X ≤ m) :
    let Q := P.prod (fieldLaw δ)
    let A := fun p : Ω × TrialField => jarMasked (N p.1, B p.1)
      (jarChanged δ T (N p.1, B p.1) (readBox Λ 0 T (N p.1)) p.2) true
    let S := fun p : Ω × TrialField =>
      if jarStopped δ T (N p.1, B p.1) (readBox Λ 0 T (N p.1)) p.2 then (1 : ℝ) else 0
    Integrable (F ∘ A) Q ∧ Integrable S Q ∧
      (∫ p, F (A p) ∂Q) ≤ 4 * (∫ ω, F (N ω, B ω) ∂P) ∧
      (∫ p, S p ∂Q) ≤ 192 * (δ : ℝ) ^ 2 * T := by
  intro Q A S
  let O := fun p : Ω × TrialField => jarMasked (N p.1, B p.1) (keepMask p.2) true
  let C := fun p : Ω × TrialField =>
    (jarEligibleCount T (N p.1, B p.1) (readBox Λ 0 T (N p.1)) p.2 : ℝ)
  have hd : IdentDistrib O (fun ω => (N ω, B ω)) Q P := jarKept_law h δ
  obtain ⟨mc, ms⟩ := jarBox_readers h Λ δ T
  obtain ⟨hc, hc'⟩ := jarCost h Λ δ T
  have bound {Z : Ω × TrialField → JarHistory} (hz : AEMeasurable Z Q) :
      Integrable (F ∘ Z) Q := by
    refine Integrable.of_bound (mf.comp_aemeasurable hz).aestronglyMeasurable m ?_
    filter_upwards with p
    rw [comp_apply, Real.norm_eq_abs, abs_of_nonneg (hf _).1]
    exact (hf _).2
  have hs : Integrable S Q := by
    have hm : AEMeasurable S Q :=
      (measurable_of_countable fun b : Bool => if b then (1 : ℝ) else 0).comp_aemeasurable ms
    refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
    filter_upwards with p
    simp only [S]
    split <;> simp
  have ho : Integrable (F ∘ O) Q := bound hd.aemeasurable_fst
  have ha : Integrable (F ∘ A) Q := bound (jarHistory_aemeas h δ mc)
  have hfib : ∀ᵐ ω ∂P,
      (∫ x, (F ∘ A) (ω, x) ∂fieldLaw δ) ≤ 4 * (∫ x, (F ∘ O) (ω, x) ∂fieldLaw δ) ∧
      (∫ x, S (ω, x) ∂fieldLaw δ) ≤ 16 * (δ : ℝ) ^ 2 * (∫ x, C (ω, x) ∂fieldLaw δ) := by
    filter_upwards [(depth_and_good h.1).2, ho.prod_right_ae, ha.prod_right_ae,
      hc.prod_right_ae, hs.prod_right_ae] with ω hw h₁ h₂ h₃ h₄
    exact (fieldBounds δ (readBox Λ 0 T (N ω))).2.2 _ _ _ _ h₁ h₂ h₃ h₄
      (jarBox_represents (X := (N ω, B ω)) ((readBox_spec hw Λ 0 T _).mpr rfl) hw δ
        (fun K => F (jarMasked (N ω, B ω) K true)) fun _ => (hf _).1)
  refine ⟨ha, hs, ?_, ?_⟩
  · have hi := compare_fibres ha ho (c := 4) (hfib.mono fun _ e => e.1)
    rwa [(hd.comp mf).integral_eq] at hi
  · refine (compare_fibres hs hc (hfib.mono fun _ e => e.2)).trans ?_
    calc
      _ ≤ 16 * (δ : ℝ) ^ 2 * (12 * (T : ℝ)) := mul_le_mul_of_nonneg_left hc' (by positivity)
      _ = _ := by ring

/-- Fatou's lemma for tests that converge almost everywhere. -/
lemma lintegral_le_limit {E : Type*} [MeasurableSpace E] {Q : Measure E} {f : ℕ → E → ℝ≥0∞}
    {g : E → ℝ≥0∞} {c : ℝ≥0∞} (hm : ∀ m, AEMeasurable (f m) Q) (hc : ∀ m, (∫⁻ p, f m p ∂Q) ≤ c)
    (hl : ∀ᵐ p ∂Q, Tendsto (fun m => f m p) atTop (𝓝 (g p))) : (∫⁻ p, g p ∂Q) ≤ c := by
  calc
    _ = ∫⁻ p, liminf (fun m => f m p) atTop ∂Q :=
      lintegral_congr_ae (hl.mono fun _ h => h.liminf_eq.symm)
    _ ≤ liminf (fun m => ∫⁻ p, f m p ∂Q) atTop := lintegral_liminf_le' hm
    _ ≤ c := liminf_le_of_frequently_le' (Eventually.of_forall hc).frequently

omit [IsProbabilityMeasure μ] in
/-- For almost every input, all large boxes give the decisions of the line. -/
lemma jarBox_eventually (h : Inputs μ P N B) (δ : unitInterval) (T : Time) :
    ∀ᵐ p ∂P.prod (fieldLaw δ), ∀ᶠ m : ℕ in atTop,
      jarChanged δ T (N p.1, B p.1) (readBox (Finset.Icc (-(m : ℤ)) m) 0 T (N p.1)) p.2 =
        jarLineMask δ T (N p.1, B p.1) p.2 ∧
      jarStopped δ T (N p.1, B p.1) (readBox (Finset.Icc (-(m : ℤ)) m) 0 T (N p.1)) p.2 =
        jarLineStopped δ T (N p.1, B p.1) p.2 := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (jarBoxRemoval Ω P N h.1)] with p hp
  obtain ⟨m, hm⟩ := hp T
  filter_upwards [eventually_ge_atTop m] with k hk
  have hk' : (m : ℤ) ≤ k := by exact_mod_cast hk
  exact hm _ (Finset.Icc_subset_Icc (neg_le_neg hk') hk') (B p.1) δ p.2

theorem jarStoppedLaw.{v} : JarStoppedLaw.{v} := by
  intro μ _ δ T Ω _ P _ N B h X Q A S
  let Λ (m : ℕ) : Finset ℤ := Finset.Icc (-(m : ℤ)) m
  let K (m : ℕ) (p : Ω × TrialField) := jarChanged δ T (X p.1) (readBox (Λ m) 0 T (N p.1)) p.2
  let R (m : ℕ) (p : Ω × TrialField) := jarStopped δ T (X p.1) (readBox (Λ m) 0 T (N p.1)) p.2
  have he := jarBox_eventually h δ T
  have mK (m : ℕ) : AEMeasurable (K m) Q := (jarBox_readers h (Λ m) δ T).1
  have mR (m : ℕ) : AEMeasurable (R m) Q := (jarBox_readers h (Λ m) δ T).2
  have hK : AEMeasurable (fun p : Ω × TrialField => jarLineMask δ T (X p.1) p.2) Q :=
    aemeasurable_of_tendsto_metrizable_ae atTop mK
      (he.mono fun p hp => tendsto_const_nhds.congr' (hp.mono fun _ e => e.1.symm))
  have hR : AEMeasurable (fun p : Ω × TrialField => jarLineStopped δ T (X p.1) p.2) Q :=
    aemeasurable_of_tendsto_metrizable_ae atTop mR
      (he.mono fun p hp => tendsto_const_nhds.congr' (hp.mono fun _ e => e.2.symm))
  have mS : NullMeasurableSet S Q := hR.nullMeasurableSet_preimage (measurableSet_singleton true)
  have : IsProbabilityMeasure Q := inferInstance
  let I : Bool → ℝ≥0∞ := fun b => if b then 1 else 0
  have mI : Measurable I := measurable_of_countable _
  refine ⟨fun Λ => jarCost h Λ δ T, mS, ?_, jarHistory_aemeas h δ hK, fun F mF => ?_⟩
  · have hq : Q S ≤ ENNReal.ofReal (192 * (δ : ℝ) ^ 2 * T) := by
      have hb (m : ℕ) : (∫⁻ p, I (R m p) ∂Q) ≤ ENNReal.ofReal (192 * (δ : ℝ) ^ 2 * T) := by
        obtain ⟨_, hs, _, hp⟩ := jarBox_law h (Λ m) δ T (F := fun _ => 0) (m := 0)
          measurable_const fun _ => ⟨le_rfl, le_rfl⟩
        have h₁ := ofReal_integral_eq_lintegral_ofReal hs
          (Eventually.of_forall fun p => by dsimp only; split <;> simp)
        refine le_of_eq_of_le (lintegral_congr fun p => ?_)
          (h₁.symm.trans_le (ENNReal.ofReal_le_ofReal hp))
        change I (R m p) = ENNReal.ofReal (if R m p then 1 else 0)
        cases R m p <;> simp [I]
      calc
        Q S = ∫⁻ p, I (jarLineStopped δ T (X p.1) p.2) ∂Q := by
          rw [← lintegral_indicator_one₀ mS]
          refine lintegral_congr fun p => ?_
          simp only [indicator, S, mem_ofPred_eq, I, Pi.one_apply]
        _ ≤ _ := lintegral_le_limit (fun m => mI.comp_aemeasurable (mR m)) hb
          (he.mono fun p hp => tendsto_const_nhds.congr'
            (hp.mono fun _ e => congrArg I e.2.symm))
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hq
  · let G (m : ℕ) (Y : JarHistory) : ℝ≥0∞ := min (F Y) m
    have mG (m : ℕ) : Measurable (G m) := mF.min measurable_const
    have fG (m : ℕ) (Y : JarHistory) : G m Y ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.natCast_ne_top m) (min_le_right _ _)
    refine lintegral_le_limit (f := fun m p => G m (jarMasked (X p.1) (K m p) true))
      (fun m => (mG m).comp_aemeasurable (jarHistory_aemeas h δ (mK m))) (fun m => ?_) ?_
    · obtain ⟨ha, _, hp, _⟩ := jarBox_law h (Λ m) δ T (F := fun Y => (G m Y).toReal) (m := m)
        (mG m).ennreal_toReal fun Y => ⟨ENNReal.toReal_nonneg,
          ENNReal.toReal_le_of_le_ofReal (Nat.cast_nonneg m)
            (by rw [ENNReal.ofReal_natCast]; exact min_le_right _ _)⟩
      have hx : Integrable (fun ω => (G m (X ω)).toReal) P := by
        refine Integrable.of_bound ((mG m).ennreal_toReal.comp
          (h.1.1.prodMk h.2.1)).aestronglyMeasurable m (Eventually.of_forall fun ω => ?_)
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.toReal_le_of_le_ofReal (Nat.cast_nonneg m)
          (by rw [ENNReal.ofReal_natCast]; exact min_le_right _ _)
      have h₁ := ofReal_integral_eq_lintegral_ofReal ha
        (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
      have h₂ := ofReal_integral_eq_lintegral_ofReal hx
        (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
      simp only [comp_apply, ENNReal.ofReal_toReal (fG m _)] at h₁ h₂
      calc
        _ = ENNReal.ofReal _ := h₁.symm
        _ ≤ ENNReal.ofReal (4 * ∫ ω, (G m (X ω)).toReal ∂P) := ENNReal.ofReal_le_ofReal hp
        _ = 4 * ∫⁻ ω, G m (X ω) ∂P := by
          rw [ENNReal.ofReal_mul (by norm_num), h₂]
          norm_num
        _ ≤ _ := by
          gcongr with ω
          exact min_le_left _ _
    · filter_upwards [he] with p hp
      have hm : Tendsto (fun m : ℕ => min (F (A p)) (m : ℝ≥0∞)) atTop (𝓝 (F (A p))) := by
        simpa using (tendsto_const_nhds (x := F (A p))).min ENNReal.tendsto_nat_nhds_top
      refine hm.congr' (hp.mono fun m e => ?_)
      change _ = min (F (jarMasked (X p.1) (K m p) true)) _
      rw [show K m p = jarLineMask δ T (X p.1) p.2 from e.1]
      rfl

end TetrominoDeposition.EveryJar
