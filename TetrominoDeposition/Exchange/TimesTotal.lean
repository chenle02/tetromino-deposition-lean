/-
Le Chen. The moments of the total mass and the end intervals. E:tt-mass-bound,
E:tt-early, E:tt-truncate and the first part of E:tt-late-mass. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.TimesRare

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Exchange

variable {Ω : Type*} [MeasurableSpace Ω]

namespace Sample

/-- The exceptional event of the witnesses. -/
def wrong (s : Sample Ω) (ν : Measure Cut) (R D : ℝ) : Set Ω :=
  {ω | ¬ ∀ᵐ o ∂ν, 0 < s.weight o ω →
    s.price o ω ≤ 16 * (4+R) ^ 2 ∧ s.meeting o ω ≤ 2 ∧
    ((⌊o.1⌋,o.2),ω) ∈ s.counted D ∧
    ∀ L, 5*R+5 ≤ L → s.capped L o ω = s.price o ω}

/-- The event of a counted encounter by time T. -/
def soon (s : Sample Ω) (D T : ℝ) : Set Ω :=
  {ω | ∃ q : ℤ × ℤ, (q,ω) ∈ s.counted D ∧ (q.1 : ℝ) ≤ T}

lemma mass_mono (s : Sample Ω) (ν : Measure Cut) (A : Set Cut) (ω : Ω) :
    s.mass ν A ω ≤ s.mass ν univ ω := by
  rw [mass, mass, Measure.restrict_univ]
  exact setLIntegral_le_lintegral _ _

lemma mass_zero {s : Sample Ω} {ν : Measure Cut} {A : Set Cut} {ω : Ω}
    (hA : MeasurableSet A) (h : ∀ᵐ o ∂ν, o ∈ A → s.weight o ω ≤ 0) : s.mass ν A ω = 0 := by
  rw [mass, setLIntegral_congr_fun_ae hA (g := fun _ => 0)
    (h.mono fun o ho ha => ENNReal.ofReal_eq_zero.mpr (ho ha))]
  simp

end Sample

namespace Family

variable {F : Family Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  (h1 : F.α ≤ 1) (hζ : 0 < F.ζ) (hR : ∀ n l, (F.sample n l).Regular)
  (hT : F.SizeTails P) (hC : F.PriceCap P)
include h1 hζ hR hT hC

/-- E:tt-mass-bound. -/
lemma total_mass {b : ℝ} (hb : 0 < b) (hZ : F.CountMoments P) (hW : F.Witness P b)
    {p ε : ℝ} (hp : 1 ≤ p) (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧ F.Uniformly fun n s =>
      ∫⁻ ω, s.mass (F.ν n) univ ω ^ p ∂P ≤ ENNReal.ofReal (C * (n : ℝ) ^ ε) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨D, hD, hW⟩ := hW
  have hJ : 0 < 2*1+8*p*(1+F.ζ) := by positivity
  obtain ⟨A, hA, hW⟩ := hW D (2*1+8*p*(1+F.ζ)) le_rfl hJ
  obtain ⟨A₁, hA₁, h₁⟩ := rare_mass h1 hζ hR hT hC hp 1 hA
  obtain ⟨A₂, hA₂, h₂⟩ := cap_power (ε := ε/2) hb hp0 (by linarith)
  obtain ⟨A₃, hA₃, h₃⟩ := hZ D p (ε/2) hD hp (by linarith)
  refine ⟨A₁ + A₂*A₃, by positivity, ?_⟩
  filter_upwards [hW, h₁, h₂, h₃, eventually_ge_atTop 1] with n hW h₁ h₂ h₃ hn l hl
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set s := F.sample n l
  set M := 16 * (4 + Real.log (2+n) ^ b) ^ 2 + 2
  have hM : 0 ≤ M := by positivity
  set E := s.wrong (F.ν n) (Real.log (2+n) ^ b) D with hE
  have hW : P E ≤ ENNReal.ofReal (A * (n : ℝ) ^ (-(2*1+8*p*(1+F.ζ)))) := hW l hl
  have hgood : ∀ ω, ω ∉ E → s.mass (F.ν n) univ ω ≤ ENNReal.ofReal M * s.count D ω := by
    intro ω hω
    have hω := not_not.mp hω
    rw [Sample.mass, Measure.restrict_univ]
    refine (cuts_counted (S := {q | (q,ω) ∈ s.counted D}) (c := ENNReal.ofReal M) ?_).trans ?_
    · filter_upwards [hω] with o ho h0
      obtain ⟨a, b, c, -⟩ := ho (ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr h0))
      exact ⟨ENNReal.ofReal_le_ofReal (add_le_add a b), c⟩
    · gcongr
      calc _ ≤ 1 * s.count D ω := by
            gcongr
            · exact ENNReal.ofReal_le_one.mpr h1
            · exact le_rfl
        _ = _ := one_mul _
  have hE' := measurableSet_toMeasurable P E
  have hbad := h₁ l hl (toMeasurable P E) (by rw [measure_toMeasurable]; exact hW)
  have hcount : ∫⁻ ω in (toMeasurable P E)ᶜ, s.mass (F.ν n) univ ω ^ p ∂P ≤
      ENNReal.ofReal (A₂ * (n : ℝ) ^ (ε/2)) * ENNReal.ofReal (A₃ * (n : ℝ) ^ (ε/2)) := by
    calc _ ≤ ∫⁻ ω in (toMeasurable P E)ᶜ, ENNReal.ofReal (M ^ p) * s.count D ω ^ p ∂P := by
          refine setLIntegral_mono' hE'.compl fun ω hω => ?_
          have := hgood ω fun he => hω (subset_toMeasurable P E he)
          calc _ ≤ (ENNReal.ofReal M * s.count D ω) ^ p := by gcongr
            _ = _ := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.ofReal_rpow_of_nonneg hM hp0.le]
      _ ≤ ∫⁻ ω, ENNReal.ofReal (M ^ p) * s.count D ω ^ p ∂P := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (M ^ p) * ∫⁻ ω, s.count D ω ^ p ∂P :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by
          gcongr
          exact h₃ l hl
  rw [← lintegral_add_compl _ hE']
  refine (add_le_add hbad hcount).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 : (n : ℝ) ^ (-1 : ℝ) ≤ (n : ℝ) ^ ε := Real.rpow_le_rpow_of_exponent_le hn' (by linarith)
  have h5 : (n : ℝ) ^ (ε/2) * (n : ℝ) ^ (ε/2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add hn0]; congr 1; ring
  calc _ ≤ A₁ * (n : ℝ) ^ ε + A₂ * A₃ * ((n : ℝ) ^ (ε/2) * (n : ℝ) ^ (ε/2)) := by
        refine add_le_add (by gcongr) (le_of_eq (by ring))
    _ = _ := by rw [h5]; ring

/-- E:tt-early. -/
lemma early_mass {b η : ℝ} (hY : F.EarlyCount P η) (hW : F.Witness P b)
    {p ε J : ℝ} (hp : 1 ≤ p) (hε : 0 < ε) (hg : F.g ≤ η*ε/2) (hJ : 0 < J) :
    ∃ C : ℝ, 0 < C ∧ F.Uniformly fun n s =>
      ∫⁻ ω, s.mass (F.ν n) {o | o.1 ≤ (n : ℝ) ^ (1-ε)} ω ^ p ∂P ≤
        ENNReal.ofReal (C * (n : ℝ) ^ (-J)) := by
  obtain ⟨D, hD, hW⟩ := hW
  have hJ' : 0 < 2*J+8*p*(1+F.ζ) := by positivity
  obtain ⟨A, hA, hW⟩ := hW D (2*J+8*p*(1+F.ζ)) le_rfl hJ'
  obtain ⟨A', hA', hY⟩ := hY D ε (2*J+8*p*(1+F.ζ)) hD hε hg hJ'
  obtain ⟨C, hC', h⟩ := rare_mass h1 hζ hR hT hC hp J (add_pos hA hA')
  refine ⟨C, hC', ?_⟩
  filter_upwards [hW, hY, h] with n hW hY h l hl
  set s := F.sample n l
  have hW : P (s.wrong (F.ν n) (Real.log (2+n) ^ b) D) ≤
    ENNReal.ofReal (A * (n : ℝ) ^ (-(2*J+8*p*(1+F.ζ)))) := hW l hl
  have hY : P (s.soon D ((n : ℝ) ^ (1-ε))) ≤
    ENNReal.ofReal (A' * (n : ℝ) ^ (-(2*J+8*p*(1+F.ζ)))) := hY l hl
  refine (zero_off P (U := s.mass (F.ν n) univ)
    (E := s.wrong (F.ν n) (Real.log (2+n) ^ b) D ∪ s.soon D ((n : ℝ) ^ (1-ε))) (by linarith)
    (fun ω => s.mass_mono _ _ ω) ?_).trans (h l hl _ ?_)
  · intro ω hω
    simp only [mem_union, Sample.wrong, Sample.soon, mem_ofPred_eq, not_or, not_not] at hω
    refine Sample.mass_zero (measurableSet_le measurable_fst measurable_const) ?_
    filter_upwards [hω.1] with o ho ht
    by_contra hw
    exact hω.2 ⟨_, (ho (not_le.mp hw)).2.2.1, (Int.floor_le _).trans ht⟩
  · rw [measure_toMeasurable]
    refine (measure_union_le _ _).trans ((add_le_add hW hY).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]

/-- E:tt-truncate. -/
lemma truncate_mass {b b₀ : ℝ} (hb : 0 < b) (hb₀ : b < b₀) (hW : F.Witness P b)
    {p J : ℝ} (hp : 1 ≤ p) (hJ : 0 < J) : ∃ C : ℝ, 0 < C ∧ F.Uniformly fun n s =>
    ∀ L, Real.log (2+n) ^ b₀ ≤ L →
      ∫⁻ ω, (∫⁻ o, ENNReal.ofReal (s.price o ω - s.capped L o ω) ∂F.ν n) ^ p ∂P ≤
        ENNReal.ofReal (C * (n : ℝ) ^ (-J)) := by
  obtain ⟨D, hD, hW⟩ := hW
  have hJ' : 0 < 2*J+8*p*(1+F.ζ) := by positivity
  obtain ⟨A, hA, hW⟩ := hW D (2*J+8*p*(1+F.ζ)) le_rfl hJ'
  obtain ⟨C, hC', h⟩ := rare_mass h1 hζ hR hT hC hp J hA
  have hd : ∀ᶠ n : ℕ in atTop, 10 ≤ Real.log (2+n) ^ (b₀-b) :=
    ((tendsto_rpow_atTop (sub_pos.mpr hb₀)).comp log_large).eventually_ge_atTop 10
  refine ⟨C, hC', ?_⟩
  filter_upwards [hW, h, hd, log_large.eventually_ge_atTop 1] with n hW h hd hl1 l hl L hL
  have hs := hR n l
  set s := F.sample n l
  have hW : P (s.wrong (F.ν n) (Real.log (2+n) ^ b) D) ≤
    ENNReal.ofReal (A * (n : ℝ) ^ (-(2*J+8*p*(1+F.ζ)))) := hW l hl
  have hR1 : 1 ≤ Real.log (2+n) ^ b := Real.one_le_rpow hl1 hb.le
  have hL5 : 5*Real.log (2+n) ^ b+5 ≤ L := by
    refine le_trans ?_ hL
    have : Real.log (2+n) ^ b₀ = Real.log (2+n) ^ (b₀-b) * Real.log (2+n) ^ b := by
      rw [← Real.rpow_add (by linarith)]; congr 1; ring
    rw [this]
    nlinarith
  have hL0 : 0 < L := by linarith
  refine (zero_off P (U := s.mass (F.ν n) univ) (by linarith) (fun ω => ?_) ?_).trans
    (h l hl _ ((measure_toMeasurable _).trans_le hW))
  · rw [Sample.mass, Measure.restrict_univ]
    refine lintegral_mono fun o => ENNReal.ofReal_le_ofReal ?_
    have a := hs.capped_nonneg L o ω hL0
    have b := hs.meeting_nonneg o ω
    simp only [Sample.weight]
    linarith
  · intro ω hω
    have hω := not_not.mp hω
    rw [lintegral_congr_ae (g := fun _ => 0)]
    · simp
    filter_upwards [hω] with o ho
    refine ENNReal.ofReal_eq_zero.mpr ?_
    by_cases hw : 0 < s.weight o ω
    · rw [(ho hw).2.2.2 L hL5, sub_self]
    · have a := hs.capped_nonneg L o ω hL0
      have b := hs.meeting_nonneg o ω
      simp only [Sample.weight, not_lt] at hw
      linarith

/-- E:tt-late-mass, with one exponent for every moment. -/
lemma late_mass {b c A : ℝ} (hb : 0 < b) (hZ : F.CountMoments P) (hW : F.Witness P b)
    (hc : 0 < c) (hA : 0 < A) (hS : F.Uniformly fun n s =>
      P {ω | ω ∉ s.meets ∨ ¬ ∀ᵐ o ∂F.ν n, F.N n / 2 ≤ o.1 → s.weight o ω = 0} ≤
        ENNReal.ofReal (A * (n : ℝ) ^ (-c)))
    {p : ℝ} (hp : 1 ≤ p) : ∃ C : ℝ, 0 < C ∧ F.Uniformly fun n s =>
      ∫⁻ ω, s.mass (F.ν n) {o | F.N n / 2 ≤ o.1} ω ^ p ∂P ≤
        ENNReal.ofReal (C * (n : ℝ) ^ (-(c/4))) := by
  obtain ⟨B, hB, h⟩ := total_mass h1 hζ hR hT hC hb hZ hW (p := 2*p) (ε := c/2)
    (by linarith) (by linarith)
  refine ⟨(A*B) ^ (1/2 : ℝ), by positivity, ?_⟩
  filter_upwards [hS, h, eventually_ge_atTop 1] with n hS h hn l hl
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hS := hS l hl
  have hs := hR n l
  set s := F.sample n l
  refine (zero_off P (U := s.mass (F.ν n) univ) (by linarith)
    (fun ω => s.mass_mono _ _ ω) ?_).trans ((event_power P _ (hs.mass_meas F.α (F.N n) univ)
      hn' hA.le hB.le ((measure_toMeasurable _).trans_le hS) (h l hl)).trans (le_of_eq ?_))
  · intro ω hω
    simp only [mem_ofPred_eq, not_or, not_not] at hω
    exact Sample.mass_zero (measurableSet_le measurable_const measurable_fst)
      (hω.2.mono fun o ho ha => (ho ha).le)
  · congr 3
    ring

end Family

end TetrominoDeposition.Exchange
