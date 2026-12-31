/-
Le Chen. P:tt-time, the one-copy inputs and the bounds on the full integrals. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.TimesOne

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Exchange

variable {Ω : Type*} [MeasurableSpace Ω]

namespace Family

variable {F : Family Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- E:tt-late-mass, second part: the integral of Y is the chance of a meeting. -/
lemma meeting_total (hR : ∀ n l, (F.sample n l).Regular) (hM : F.MeetingIdentity P)
    {c A : ℝ} (hA : 0 < A) (hS : F.Uniformly fun n s =>
      P {ω | ω ∉ s.meets ∨ ¬ ∀ᵐ o ∂F.ν n, F.N n / 2 ≤ o.1 → s.weight o ω = 0} ≤
        ENNReal.ofReal (A * (n : ℝ) ^ (-c))) :
    F.Uniformly fun n s =>
      1 - A * (n : ℝ) ^ (-c) ≤ ∫ o, ∫ ω, s.meeting o ω ∂P ∂F.ν n ∧
        ∫ o, ∫ ω, s.meeting o ω ∂P ∂F.ν n ≤ 1 := by
  filter_upwards [hM, hS] with n hM hS l hl
  have hM := hM l hl
  have hs := hR n l
  set s := F.sample n l
  have hnn : ∀ z : Cut × Ω, 0 ≤ Function.uncurry s.meeting z := fun z => hs.meeting_nonneg z.1 z.2
  have hi := cut_integrable (P := P) (ν := F.ν n) hs.meeting hnn zero_le_one (by
    refine (le_of_eq hM).trans ?_
    rw [ENNReal.ofReal_one]
    exact prob_le_one)
  have hy : ∫ o, ∫ ω, s.meeting o ω ∂P ∂F.ν n = P.real s.meets := by
    have e : ∫ o, ∫ ω, s.meeting o ω ∂P ∂F.ν n =
        ∫ z, Function.uncurry s.meeting z ∂(F.ν n).prod P := (integral_prod _ hi.1).symm
    rw [e, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn)
      hs.meeting.aestronglyMeasurable, lintegral_prod_symm' _ hs.meeting.ennreal_ofReal]
    exact congrArg ENNReal.toReal hM
  rw [hy]
  refine ⟨?_, measureReal_le_one⟩
  have hc : P.real s.meetsᶜ ≤ A * (n : ℝ) ^ (-c) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity)
      ((measure_mono fun ω hω => Or.inl hω).trans (hS l hl))
  have := probReal_compl_eq_one_sub (μ := P) hs.meets
  linarith

end Family

theorem times.{u} : TimesSupply.{u} := by
  intro b b₀ hb hb₀ Ω _ P _ F η h0 h1 hζ hζ' hη _ _ hR hM hT hZ hY hC hW hS
  obtain ⟨c, A, hc, hA, hS⟩ := hS
  have hS' : F.Uniformly fun n s =>
      P {ω | ω ∉ s.meets ∨ ¬ ∀ᵐ o ∂F.ν n, F.N n / 2 ≤ o.1 → s.weight o ω = 0} ≤
        ENNReal.ofReal (A * (n : ℝ) ^ (-c)) := hS
  have hmeet := Family.meeting_total hR hM hA hS'
  refine ⟨⟨fun p ε hp hε => Family.total_mass h1 hζ hR hT hC hb hZ hW hp hε,
    fun p ε J hp hε hg hJ => Family.early_mass h1 hζ hR hT hC hY hW hp hε hg hJ,
    fun p J hp hJ => Family.truncate_mass h1 hζ hR hT hC hb hb₀ hW hp hJ,
    c/4, by positivity, fun p hp => Family.late_mass h1 hζ hR hT hC hb hZ hW hc hA hS' hp,
    A, hA, ?_⟩, ?_⟩
  · filter_upwards [hmeet, eventually_ge_atTop 1] with n h hn l hl
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    refine ⟨le_trans ?_ (h l hl).1, (h l hl).2⟩
    have : (n : ℝ) ^ (-c) ≤ (n : ℝ) ^ (-(c/4)) :=
      Real.rpow_le_rpow_of_exponent_le hn' (by linarith)
    have := mul_le_mul_of_nonneg_left this hA.le
    linarith
  intro ρ hρ hρ1 hg bad hbad
  refine ⟨?_, ?_⟩
  · obtain ⟨c', A', hc', hA', hB⟩ := hbad
    set a := min 1 (min (c/4) (c'/4)) with ha
    have ha1 : a ≤ 1 := min_le_left _ _
    have hac : a ≤ c/4 := (min_le_right _ _).trans (min_le_left _ _)
    have hac' : a ≤ c'/4 := (min_le_right _ _).trans (min_le_right _ _)
    have ha0 : 0 < a := lt_min one_pos (lt_min (by positivity) (by positivity))
    obtain ⟨C₁, hC₁, h₁⟩ := Family.truncate_mass h1 hζ hR hT hC hb hb₀ hW le_rfl one_pos
    obtain ⟨C₂, hC₂, h₂⟩ := Family.outside_mass h1 hζ hζ' hR hT hC hb hZ hY hW hc hA hS'
      hρ hg ha1 hac
    obtain ⟨C₃, hC₃, h₃⟩ := Family.discarded_mass (b₀ := b₀) h1 hζ hζ' hR hT hC hb hZ hW
      hc' hA' hB ha1 hac'
    refine ⟨a, ha0, fun β hβ => ?_⟩
    obtain ⟨C₄, hC₄, h₄⟩ := Family.total_mass h1 hζ hR hT hC hb hZ hW le_rfl hβ
    set K := 3 + (4 * 2 ^ (b₀*2) + 2) + 2*C₁ + 2*C₂ + C₃ + C₄ with hK
    have hp : (0 : ℝ) < 2 ^ (b₀*2) := by positivity
    refine ⟨K, b₀*2, by positivity, ?_⟩
    filter_upwards [h₁, h₂, h₃, h₄, hB, Family.cap_ae hR hC b₀, cap_log (hb.trans hb₀),
      Family.bulk_pos h0 hζ hρ, log_large.eventually_ge_atTop 1, eventually_ge_atTop 1]
      with n h₁ h₂ h₃ h₄ hB h₅ h₆ h₇ hl1 hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have ht := Family.bulk_top h1 hζ' ρ hn
    have hlog : 0 ≤ Real.log (n : ℝ) ^ (b₀*2) := Real.rpow_nonneg (Real.log_nonneg hn') _
    have hna : (n : ℝ) ^ (-1 : ℝ) ≤ (n : ℝ) ^ (-a) :=
      Real.rpow_le_rpow_of_exponent_le hn' (by linarith)
    have hq : (0 : ℝ) < (n : ℝ) ^ (-a) := by positivity
    refine ⟨normal_prob h₇ ht, cap b₀ n, C₄ * (n : ℝ) ^ β, C₃ * (n : ℝ) ^ (-a),
      2*(C₁+C₂) * (n : ℝ) ^ (-a), ⟨⟨le_rfl, measureReal_nonneg, cap_nonneg _ _, by positivity,
        by positivity⟩, by positivity, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · refine (Family.volume_upper h1 hζ' ρ hn).trans ?_
      gcongr
      linarith
    · refine h₆.trans ?_
      gcongr
      linarith
    · gcongr; linarith
    · gcongr; linarith
    · gcongr; linarith
    · intro l hl
      have h₁ := h₁ l hl _ le_rfl
      have h₄ := h₄ l hl
      simp only [ENNReal.rpow_one] at h₁ h₄
      refine Family.interfaces (hR n l) (Real.rpow_pos_of_pos (by linarith) _) (by positivity)
        (by positivity) (by positivity) h₇ ht (hB l hl).1 (h₅ l hl) h₄
        (h₁.trans (ENNReal.ofReal_le_ofReal ?_))
        ((h₂ l hl).trans (ENNReal.ofReal_le_ofReal ?_)) (h₃ l hl)
      · nlinarith [mul_le_mul_of_nonneg_left hna hC₁.le, mul_pos hC₂ hq]
      · nlinarith [mul_pos hC₁ hq]
  · intro I hI
    refine ⟨fun ξ hξ => ?_, c, A, hc, hA, ?_⟩
    · obtain ⟨C, hC', h⟩ := Family.total_mass h1 hζ hR hT hC hb hZ hW le_rfl hξ
      refine ⟨C, hC', ?_⟩
      filter_upwards [hI, h] with n hI h l hl
      have h := h l hl
      simp only [ENNReal.rpow_one] at h
      have hi := (hR n l).integrals (P := P) (ν := F.ν n) (by positivity) h
      rw [hI l hl]
      change 0 ≤ (∫ o, ∫ ω, (F.sample n l).price o ω ∂P ∂F.ν n) ∧
        (∫ o, ∫ ω, (F.sample n l).price o ω ∂P ∂F.ν n) ≤ _
      exact ⟨hi.2.2.1, by linarith [hi.2.2.2.1, hi.2.2.2.2]⟩
    · filter_upwards [hI, hmeet] with n hI h l hl
      have h := h l hl
      rw [hI l hl]
      change |1 - ∫ o, ∫ ω, (F.sample n l).meeting o ω ∂P ∂F.ν n| ≤ _
      rw [abs_of_nonneg (by linarith [h.2])]
      linarith [h.1]

end TetrominoDeposition.Exchange
