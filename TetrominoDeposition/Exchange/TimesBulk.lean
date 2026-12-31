/-
Le Chen. The size of the bulk of cuts and the mass at far sites. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.TimesTotal

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Exchange

variable {Ω : Type*} [MeasurableSpace Ω]

lemma bulk_meas (n N ρ : ℝ) : MeasurableSet (bulk n N ρ) := by
  have h : Measurable fun o : Cut => |(o.2 : ℝ)| :=
    (measurable_from_top (f := fun z : ℤ => |(z : ℝ)|)).comp measurable_snd
  exact (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter (measurableSet_le h measurable_const))

lemma far_meas (r : ℝ) : MeasurableSet {o : Cut | r < |(o.2 : ℝ)|} :=
  measurableSet_lt measurable_const
    ((measurable_from_top (f := fun z : ℤ => |(z : ℝ)|)).comp measurable_snd)

namespace Family

variable {F : Family Ω} {P : Measure Ω}

lemma bulk_upper (h1 : F.α ≤ 1) (hζ : F.ζ < 1/2) (ρ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    F.ν n (bulk n (F.N n) ρ) ≤ ENNReal.ofReal (3 * (n : ℝ) ^ (11/2 : ℝ)) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hN : 0 ≤ F.N n := Real.rpow_nonneg (by linarith) _
  have h4 : (0 : ℝ) ≤ (n : ℝ) ^ (4 : ℝ) := by positivity
  calc _ ≤ F.ν n {o | |(o.2 : ℝ)| ≤ (n : ℝ) ^ (4 : ℝ)} :=
        measure_mono fun o (ho : o ∈ bulk n (F.N n) ρ) => ho.2.2
    _ ≤ ENNReal.ofReal F.α * ENNReal.ofReal (F.N n) * ENNReal.ofReal (2*(n : ℝ) ^ (4 : ℝ)+1) :=
        cuts_sites h4
    _ ≤ 1 * ENNReal.ofReal (F.N n) * ENNReal.ofReal (2*(n : ℝ) ^ (4 : ℝ)+1) := by
        gcongr; exact ENNReal.ofReal_le_one.mpr h1
    _ = ENNReal.ofReal (F.N n * (2*(n : ℝ) ^ (4 : ℝ)+1)) := by
        rw [one_mul, ← ENNReal.ofReal_mul hN]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have ha : F.N n ≤ (n : ℝ) ^ (3/2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn' (by linarith)
        have hb : 1 ≤ (n : ℝ) ^ (4 : ℝ) := Real.one_le_rpow hn' (by norm_num)
        have hc : (n : ℝ) ^ (3/2 : ℝ) * (n : ℝ) ^ (4 : ℝ) = (n : ℝ) ^ (11/2 : ℝ) := by
          rw [← Real.rpow_add (by linarith)]; norm_num
        calc _ ≤ (n : ℝ) ^ (3/2 : ℝ) * (3 * (n : ℝ) ^ (4 : ℝ)) := by
              gcongr; linarith
          _ = _ := by rw [← hc]; ring

lemma bulk_top (h1 : F.α ≤ 1) (hζ : F.ζ < 1/2) (ρ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    F.ν n (bulk n (F.N n) ρ) ≠ ⊤ :=
  ((bulk_upper h1 hζ ρ hn).trans_lt ENNReal.ofReal_lt_top).ne

lemma volume_upper (h1 : F.α ≤ 1) (hζ : F.ζ < 1/2) (ρ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    F.volume ρ n ≤ 3 * (n : ℝ) ^ (11/2 : ℝ) :=
  ENNReal.toReal_le_of_le_ofReal (by positivity) (bulk_upper h1 hζ ρ hn)

/-- The bulk has positive measure for all large n. -/
lemma bulk_pos (h0 : 0 < F.α) (hζ : 0 < F.ζ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ n : ℕ in atTop, F.ν n (bulk n (F.N n) ρ) ≠ 0 := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (F.ζ+ρ/8)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_gt_atTop 2, eventually_ge_atTop 1] with n h2 hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set a := (n : ℝ) ^ (1-ρ/8)
  have ha : 0 < a := by positivity
  have hN : F.N n = a * (n : ℝ) ^ (F.ζ+ρ/8) := by
    rw [← Real.rpow_add hn', N]; congr 1; ring
  have hlt : a < F.N n / 2 := by rw [hN]; nlinarith
  have hsub : Ioo a (F.N n / 2) ×ˢ {(0 : ℤ)} ⊆ bulk n (F.N n) ρ := by
    rintro ⟨t,z⟩ ⟨ht, hz⟩
    have hz : z = 0 := hz
    subst hz
    exact ⟨ht.1.le, ht.2.le, by simp⟩
  have hr : (MeasureTheory.MeasureSpace.volume : Measure ℝ).restrict (Ioo 0 (F.N n)) (Ioo a (F.N n / 2)) =
      ENNReal.ofReal (F.N n / 2 - a) := by
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr, Real.volume_Ioo]
    intro t ht
    exact ⟨ha.trans ht.1, by linarith [ht.2]⟩
  refine (lt_of_lt_of_le ?_ (measure_mono hsub)).ne'
  rw [ν, cuts, Measure.prod_prod, Measure.count_singleton, mul_one, smul_apply, hr, smul_eq_mul]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr h0).ne' (ENNReal.ofReal_pos.mpr (by linarith)).ne'

/-- Exponential decay in n is below every power. -/
lemma exp_power {c : ℝ} (hc : 0 < c) (J : ℝ) : ∀ᶠ n : ℕ in atTop,
    Real.exp (-c*n) ≤ (n : ℝ) ^ (-J) := by
  have h := ((isLittleO_exp_neg_mul_rpow_atTop hc (-J)).comp_tendsto
    tendsto_natCast_atTop_atTop).bound one_pos
  filter_upwards [h] with n hn
  simp only [Function.comp, one_mul, Real.norm_eq_abs, Real.abs_exp] at hn
  rwa [abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] at hn

/-- No weight beyond n^4, except on a rare event. -/
lemma far_mass [IsProbabilityMeasure P] (h1 : F.α ≤ 1) (hζ : 0 < F.ζ) (hζ' : F.ζ < 1/2)
    (hR : ∀ n l, (F.sample n l).Regular) (hT : F.SizeTails P) (hC : F.PriceCap P)
    (J : ℝ) : ∃ C : ℝ, 0 < C ∧ F.Uniformly fun n s =>
      ∫⁻ ω, s.mass (F.ν n) {o | (n : ℝ) ^ (4 : ℝ) < |(o.2 : ℝ)|} ω ∂P ≤
        ENNReal.ofReal (C * (n : ℝ) ^ (-J)) := by
  obtain ⟨c, A, hc, hA, hT'⟩ := id hT
  obtain ⟨C, hC0, h⟩ := rare_mass h1 hζ hR hT hC le_rfl J hA
  refine ⟨C, hC0, ?_⟩
  have hbig : ∀ᶠ n : ℕ in atTop, A * F.N n + n ≤ (n : ℝ) ^ (4 : ℝ) - 1 := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (A+2),
      eventually_ge_atTop 1] with n hn hn1
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have ha : F.N n ≤ (n : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn' (by linarith)
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at ha
    have hA2 : A * F.N n ≤ A * (n : ℝ) ^ 2 := by gcongr
    have h2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have h3 : 1 ≤ (n : ℝ) ^ 2 := by nlinarith
    have h4 : (A+2) * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := by
      calc _ ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 2 := by gcongr; linarith
        _ = _ := by ring
    nlinarith
  filter_upwards [hT', h, hC, hbig, exp_power hc (2*J+8*1*(1+F.ζ))] with n hT' h hC hbig he l hl
  have hs := hR n l
  set s := F.sample n l
  have hP : P {ω | A * F.N n + n < s.reach ω + s.steps ω} ≤
      ENNReal.ofReal (A * (n : ℝ) ^ (-(2*J+8*1*(1+F.ζ)))) :=
    (hT' l hl n (Nat.cast_nonneg n)).trans (ENNReal.ofReal_le_ofReal (by gcongr))
  have hE : MeasurableSet {ω | A * F.N n + n < s.reach ω + s.steps ω} :=
    measurableSet_lt measurable_const (hs.reach.add hs.steps)
  have hm := h l hl _ hP
  simp only [ENNReal.rpow_one] at hm
  refine le_trans ?_ hm
  rw [← lintegral_indicator hE]
  refine lintegral_mono_ae ?_
  filter_upwards [hC l hl] with ω hω
  by_cases hb : A * F.N n + n < s.reach ω + s.steps ω
  · rw [indicator_of_mem (show ω ∈ {ω | A * F.N n + n < s.reach ω + s.steps ω} from hb)]
    exact s.mass_mono _ _ ω
  · refine (Sample.mass_zero (far_meas _) ?_).trans_le zero_le
    filter_upwards [hω] with o ho hf
    by_contra hw
    have h1 := (ho (not_le.mp hw)).2.2
    have h2 := (hs.sizes ω).2
    have h3 : (n : ℝ) ^ (4 : ℝ) < |(o.2 : ℝ)| := hf
    linarith

end Family

end TetrominoDeposition.Exchange
