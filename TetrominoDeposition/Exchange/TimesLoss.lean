/-
Le Chen. The mass outside the bulk and the mass of the discarded tests. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.TimesBulk
public import TetrominoDeposition.Exchange.TimesIntegral

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Exchange

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Iterated almost everywhere statements, clocks first. -/
lemma prod_ae {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure Cut} [SigmaFinite ν]
    {p : Cut × Ω → Prop} (hp : MeasurableSet {z | p z}) (h : ∀ᵐ ω ∂P, ∀ᵐ o ∂ν, p (o,ω)) :
    ∀ᵐ z ∂ν.prod P, p z := by
  have hs : ∀ᵐ w ∂P.prod ν, p w.swap :=
    (Measure.ae_prod_iff_ae_ae (p := fun w : Ω × Cut => p w.swap) (measurable_swap hp)).mpr h
  rw [← Measure.prod_swap]
  exact (ae_map_iff measurable_swap.aemeasurable hp).mpr hs

/-- The envelope of X^L+Y at L = log^b₀(2+n). -/
def cap (b₀ : ℝ) (n : ℕ) : ℝ := 4 * (Real.log (2+n) ^ b₀) ^ 2 + 2

lemma cap_nonneg (b₀ : ℝ) (n : ℕ) : 0 ≤ cap b₀ n := by unfold cap; positivity

namespace Family

variable {F : Family Ω} {P : Measure Ω} [IsProbabilityMeasure P]

instance (n : ℕ) : SigmaFinite (F.ν n) := inferInstanceAs (SigmaFinite (cuts F.α (F.N n)))

lemma cap_ae (hR : ∀ n l, (F.sample n l).Regular) (hC : F.PriceCap P) (b₀ : ℝ) :
    F.Uniformly fun n s => ∀ᵐ ω ∂P, ∀ᵐ o ∂F.ν n,
      s.meeting o ω ≤ 2 ∧ s.capped (Real.log (2+n) ^ b₀) o ω + s.meeting o ω ≤ cap b₀ n := by
  filter_upwards [hC, log_large.eventually_ge_atTop 1] with n hC hl1 l hl
  have hL : 0 < Real.log (2+n) ^ b₀ := Real.rpow_pos_of_pos (by linarith) _
  filter_upwards [hC l hl] with ω hω
  filter_upwards [hω] with o ho
  have hs := hR n l
  have hm : (F.sample n l).meeting o ω ≤ 2 := by
    by_cases hw : 0 < (F.sample n l).weight o ω
    · exact (ho hw).2.1
    · have := hs.price_nonneg o ω
      simp only [Sample.weight, not_lt] at hw
      linarith
  exact ⟨hm, add_le_add (hs.capped_cap _ o ω hL) hm⟩

/-- The three parts of the complement of the bulk. -/
lemma outside_mass {b η c A ρ : ℝ} (h1 : F.α ≤ 1) (hζ : 0 < F.ζ) (hζ' : F.ζ < 1/2)
    (hR : ∀ n l, (F.sample n l).Regular) (hT : F.SizeTails P) (hC : F.PriceCap P)
    (hb : 0 < b) (hZ : F.CountMoments P) (hY : F.EarlyCount P η) (hW : F.Witness P b)
    (hc : 0 < c) (hA : 0 < A) (hS : F.Uniformly fun n s =>
      P {ω | ω ∉ s.meets ∨ ¬ ∀ᵐ o ∂F.ν n, F.N n / 2 ≤ o.1 → s.weight o ω = 0} ≤
        ENNReal.ofReal (A * (n : ℝ) ^ (-c)))
    (hρ : 0 < ρ) (hg : F.g ≤ η*ρ/16) {a : ℝ} (ha1 : a ≤ 1) (hac : a ≤ c/4) :
    ∃ C : ℝ, 0 < C ∧ F.Uniformly fun n s =>
      ∫⁻ ω, s.mass (F.ν n) (bulk n (F.N n) ρ)ᶜ ω ∂P ≤ ENNReal.ofReal (C * (n : ℝ) ^ (-a)) := by
  obtain ⟨A₁, hA₁, h₁⟩ := early_mass h1 hζ hR hT hC hY hW le_rfl (ε := ρ/8) (J := 1)
    (by linarith) (by linarith) one_pos
  obtain ⟨A₂, hA₂, h₂⟩ := late_mass h1 hζ hR hT hC hb hZ hW hc hA hS le_rfl
  obtain ⟨A₃, hA₃, h₃⟩ := far_mass h1 hζ hζ' hR hT hC 1
  refine ⟨A₁+A₂+A₃, by positivity, ?_⟩
  filter_upwards [h₁, h₂, h₃, eventually_ge_atTop 1] with n h₁ h₂ h₃ hn l hl
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h₁ := h₁ l hl
  have h₂ := h₂ l hl
  simp only [ENNReal.rpow_one] at h₁ h₂
  have hs := hR n l
  set s := F.sample n l
  have hsub : (bulk n (F.N n) ρ)ᶜ ⊆ ({o | o.1 ≤ (n : ℝ) ^ (1-ρ/8)} ∪ {o | F.N n / 2 ≤ o.1}) ∪
      {o | (n : ℝ) ^ (4 : ℝ) < |(o.2 : ℝ)|} := by
    intro o ho
    by_contra hx
    simp only [mem_union, mem_ofPred_eq, not_or, not_le, not_lt] at hx
    exact ho ⟨hx.1.1.le, hx.1.2.le, hx.2⟩
  have hpt : ∀ ω, s.mass (F.ν n) (bulk n (F.N n) ρ)ᶜ ω ≤
      (s.mass (F.ν n) {o | o.1 ≤ (n : ℝ) ^ (1-ρ/8)} ω + s.mass (F.ν n) {o | F.N n / 2 ≤ o.1} ω) +
        s.mass (F.ν n) {o | (n : ℝ) ^ (4 : ℝ) < |(o.2 : ℝ)|} ω := fun ω =>
    (lintegral_mono_set hsub).trans ((lintegral_union_le _ _ _).trans
      (add_le_add_left (lintegral_union_le _ _ _) _))
  refine (lintegral_mono hpt).trans ?_
  have hm : ∀ A, Measurable (s.mass (F.ν n) A) := hs.mass_meas F.α (F.N n)
  have hm2 : Measurable fun ω => s.mass (F.ν n) {o | o.1 ≤ (n : ℝ) ^ (1-ρ/8)} ω +
    s.mass (F.ν n) {o | F.N n / 2 ≤ o.1} ω := (hm _).add (hm _)
  rw [lintegral_add_left hm2, lintegral_add_left (hm _)]
  refine (add_le_add (add_le_add h₁ h₂) (h₃ l hl)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 : (n : ℝ) ^ (-1 : ℝ) ≤ (n : ℝ) ^ (-a) :=
    Real.rpow_le_rpow_of_exponent_le hn' (by linarith)
  have h5 : (n : ℝ) ^ (-(c/4)) ≤ (n : ℝ) ^ (-a) :=
    Real.rpow_le_rpow_of_exponent_le hn' (by linarith)
  rw [add_mul, add_mul]
  gcongr

/-- The discarded mass on the bulk, before normalization. -/
lemma discarded_mass {b b₀ c A ρ : ℝ} {bad : ℕ → Ordered.Offers → Set (Cut × Ω)}
    (h1 : F.α ≤ 1) (hζ : 0 < F.ζ) (hζ' : F.ζ < 1/2)
    (hR : ∀ n l, (F.sample n l).Regular) (hT : F.SizeTails P) (hC : F.PriceCap P)
    (hb : 0 < b) (hZ : F.CountMoments P) (hW : F.Witness P b) (hc : 0 < c) (hA : 0 < A)
    (hB : ∀ᶠ n : ℕ in atTop, ∀ l : Ordered.Offers, l.allowed n (F.W n) F.g →
      MeasurableSet (bad n l) ∧ ∃ E : Set Ω, MeasurableSet E ∧
        P E ≤ ENNReal.ofReal (A * (n : ℝ) ^ (-c)) ∧
        ∀ᵐ o ∂(F.ν n).restrict (bulk n (F.N n) ρ),
          P {ω | (o,ω) ∈ bad n l ∧ ω ∉ E} ≤ ENNReal.ofReal (A * (n : ℝ) ^ (-20 : ℝ)))
    {a : ℝ} (ha1 : a ≤ 1) (hac : a ≤ c/4) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ l : Ordered.Offers, l.allowed n (F.W n) F.g →
      ∫⁻ z in bad n l ∩ bulk n (F.N n) ρ ×ˢ univ,
        ENNReal.ofReal ((F.sample n l).capped (Real.log (2+n) ^ b₀) z.1 z.2 +
          (F.sample n l).meeting z.1 z.2) ∂(F.ν n).prod P ≤
        ENNReal.ofReal (C * (n : ℝ) ^ (-a)) := by
  obtain ⟨B, hB0, h₁⟩ := total_mass h1 hζ hR hT hC hb hZ hW (p := 2*1) (ε := c/2)
    (by norm_num) (by linarith)
  obtain ⟨K, hK, h₂⟩ := log_power (b₀*2) one_pos
  refine ⟨(A*B) ^ (1/2 : ℝ) + (4*K+2)*(A*3), by positivity, ?_⟩
  filter_upwards [hB, h₁, h₂, cap_ae hR hC b₀, log_large.eventually_ge_atTop 1,
    eventually_ge_atTop 1] with n hB h₁ h₂ h₃ hl1 hn l hl
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hL : 0 < Real.log (2+n) ^ b₀ := Real.rpow_pos_of_pos (by linarith) _
  obtain ⟨hbad, E, hE, hPE, hsec⟩ := hB l hl
  have hs := hR n l
  have h₃ := h₃ l hl
  have h₁ := h₁ l hl
  set s := F.sample n l
  set B' := bulk n (F.N n) ρ with hB'
  have hBm : MeasurableSet B' := bulk_meas _ _ _
  let f : Cut × Ω → ENNReal := fun z =>
    ENNReal.ofReal (s.capped (Real.log (2+n) ^ b₀) z.1 z.2 + s.meeting z.1 z.2)
  let U : Set (Cut × Ω) := univ ×ˢ E
  let V : Set (Cut × Ω) := (bad n l ∩ univ ×ˢ Eᶜ) ∩ B' ×ˢ univ
  have hsub : bad n l ∩ B' ×ˢ univ ⊆ U ∪ V := by
    rintro ⟨o,ω⟩ ⟨h, h'⟩
    by_cases hω : ω ∈ E
    · exact Or.inl ⟨mem_univ _, hω⟩
    · exact Or.inr ⟨⟨h, mem_univ _, hω⟩, h'⟩
  have hU : ∫⁻ z in U, f z ∂(F.ν n).prod P ≤
      ENNReal.ofReal ((A*B) ^ (1/2 : ℝ) * (n : ℝ) ^ ((-c+c/2)/2)) := by
    refine le_trans ?_ (event_power (p := 1) P E (hs.mass_meas F.α (F.N n) univ) hn0 hA.le hB0.le
      hPE h₁)
    calc _ ≤ ∫⁻ z in U, ENNReal.ofReal (Function.uncurry s.weight z) ∂(F.ν n).prod P := by
          refine lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_
          exact add_le_add_left (hs.capped_le _ z.1 z.2 hL) _
      _ = _ := by
          simp only [U]
          rw [← Measure.prod_restrict, Measure.restrict_univ,
            lintegral_prod_symm' _ hs.weight_meas.ennreal_ofReal]
          simp only [ENNReal.rpow_one, Sample.mass, Measure.restrict_univ]
          rfl
  have hVm : MeasurableSet V :=
    (hbad.inter (MeasurableSet.univ.prod hE.compl)).inter (hBm.prod MeasurableSet.univ)
  have hPV : (F.ν n).prod P V ≤
      ENNReal.ofReal (A * (n : ℝ) ^ (-20 : ℝ)) * ENNReal.ofReal (3 * (n : ℝ) ^ (11/2 : ℝ)) := by
    rw [Measure.prod_apply hVm]
    calc _ ≤ ∫⁻ o, B'.indicator (fun _ => ENNReal.ofReal (A * (n : ℝ) ^ (-20 : ℝ))) o ∂F.ν n := by
          refine lintegral_mono_ae ?_
          filter_upwards [(ae_restrict_iff' hBm).mp hsec] with o ho
          by_cases hoB : o ∈ B'
          · rw [indicator_of_mem hoB]
            refine (measure_mono ?_).trans (ho hoB)
            rintro ω ⟨⟨h, h'⟩, -⟩
            exact ⟨h, h'.2⟩
          · rw [indicator_of_notMem hoB]
            refine le_of_eq (measure_mono_null (t := ∅) ?_ measure_empty)
            rintro ω ⟨-, h⟩
            exact hoB h.1
      _ = ENNReal.ofReal (A * (n : ℝ) ^ (-20 : ℝ)) * F.ν n B' := lintegral_indicator_const hBm _
      _ ≤ _ := by gcongr; exact bulk_upper h1 hζ' ρ hn
  have hcap : cap b₀ n ≤ (4*K+2) * n := by
    have : (Real.log (2+n) ^ b₀) ^ 2 ≤ K * n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      simpa using h₂
    unfold cap
    nlinarith
  have hV : ∫⁻ z in V, f z ∂(F.ν n).prod P ≤
      ENNReal.ofReal ((4*K+2)*(A*3) * (n : ℝ) ^ (-1 : ℝ)) := by
    have hae : ∀ᵐ z ∂(F.ν n).prod P, f z ≤ ENNReal.ofReal (cap b₀ n) := by
      have hf : Measurable f := ((hs.capped _).add hs.meeting).ennreal_ofReal
      refine prod_ae (p := fun z => f z ≤ ENNReal.ofReal (cap b₀ n))
        (measurableSet_le hf measurable_const) ?_
      filter_upwards [h₃] with ω hω
      filter_upwards [hω] with o ho
      exact ENNReal.ofReal_le_ofReal ho.2
    calc _ ≤ ∫⁻ _ in V, ENNReal.ofReal (cap b₀ n) ∂(F.ν n).prod P :=
          lintegral_mono_ae (ae_restrict_of_ae hae)
      _ = ENNReal.ofReal (cap b₀ n) * (F.ν n).prod P V := by
          rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ENNReal.ofReal ((4*K+2) * n) * (ENNReal.ofReal (A * (n : ℝ) ^ (-20 : ℝ)) *
            ENNReal.ofReal (3 * (n : ℝ) ^ (11/2 : ℝ))) := by gcongr
      _ = ENNReal.ofReal ((4*K+2)*(A*3) *
            ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-20 : ℝ) * (n : ℝ) ^ (11/2 : ℝ))) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            Real.rpow_one]
          congr 1; ring
      _ ≤ _ := by
          rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
          exact Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)
  refine (lintegral_mono_set hsub).trans ((lintegral_union_le _ _ _).trans
    ((add_le_add hU hV).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul ((A*B) ^ (1/2 : ℝ))]
  refine ENNReal.ofReal_le_ofReal (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn' (by linarith)) (by positivity)
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn' (by linarith)) (by positivity)

end Family

end TetrominoDeposition.Exchange
