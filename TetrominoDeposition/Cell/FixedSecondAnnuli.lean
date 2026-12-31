/-
Le Chen. FixedTests step 2, the stationary term of the mean: E Φ_ε ≤ C_ε B under σ, and Φ_ε
finite σ-a.s. Book, Chapter 15: use E:fixed-oscillation out to radius ⌈W⌉ = ⌈B²⌉; on each
annulus R < |x| ≤ 2R the expected positive excess is at most C R²/(ε R/(2B))³; sum over the
doubling radii.

Here Φ_ε(X) = sup_x (X x − ε|x|/(2B)) (`FixedSecond.penalized`), σ is pinned
(X 0 = 0 a.s.) and satisfies `SpatialMoments σ id K`, as in
`StationaryRoughness`. The oscillation moments come from the proved
`spatialOscillation` at q = 1 and q = 4. The constant C depends only on K;
it precedes σ, B and ε, and C_ε = C/ε³.

Proved here, with no holes:
* `penal_le`: pathwise Φ-term bound by the inner oscillation plus the sum
  of the annular excesses;
* `hinge4`: (o − b)₊ ≤ o⁴/b³;
* `penalized_mean`: a.s. boundedness, integrability, E Φ_ε ≤ C B/ε³.
The annular sum is taken in ℝ≥0∞, so its finiteness a.s. is proved, not
assumed.
-/
module

public import TetrominoDeposition.Cell.FixedSecondMean
public import TetrominoDeposition.Cell.SpatialOscillationClosure

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Cell.FixedSecond

open Graphical

/-- The oscillation at zero out to radius n. -/
abbrev osc (n : ℕ) (X : Profile ℝ) : ℝ := Gaussian.oscillation n 0 X

lemma le_osc {n : ℕ} {x : ℤ} (hx : x.natAbs ≤ n) (X : Profile ℝ) :
    |X x - X 0| ≤ osc n X := by
  have hm : x ∈ Gaussian.radius n := by
    simp only [Gaussian.radius, Finset.mem_Icc]
    omega
  have h := Finset.le_sup' (fun i => |X (0 + i) - X 0|) hm
  unfold osc Gaussian.oscillation
  simp only [zero_add] at h ⊢
  exact h

lemma osc_nonneg (n : ℕ) (X : Profile ℝ) : 0 ≤ osc n X := by
  have h := le_osc (n := n) (x := 0) (by simp) X
  simpa using h

lemma osc_meas (n : ℕ) : Measurable (osc n) := by
  have H : (Gaussian.radius n).Nonempty := ⟨0, by simp [Gaussian.radius]⟩
  have e : osc n = (Gaussian.radius n).sup' H
      (fun i (X : Profile ℝ) => |X (0 + i) - X 0|) := by
    funext X
    rw [Finset.sup'_apply]
    rfl
  rw [e]
  exact Finset.measurable_sup' _ fun i _ =>
    continuous_abs.measurable.comp
      (Measurable.sub (measurable_pi_apply (0 + i)) (measurable_pi_apply (0:ℤ)))

/-- Every distance beyond n₀ lies in one doubling annulus. -/
lemma annulus {n0 m : ℕ} (h0 : 0 < n0) (hm : n0 < m) :
    ∃ k : ℕ, n0 * 2^k < m ∧ m ≤ n0 * 2^(k+1) := by
  · have hex : ∃ k : ℕ, m ≤ n0 * 2^(k+1) := by
      refine ⟨m, ?_⟩
      have h1 : m < 2^m := Nat.lt_two_pow_self
      have h2 : 2^m ≤ 2^(m+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : 2^(m+1) ≤ n0 * 2^(m+1) := Nat.le_mul_of_pos_left _ h0
      omega
    classical
    refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
    rcases Nat.eq_zero_or_eq_succ_pred (Nat.find hex) with hk | hk
    · rw [hk]; simpa using hm
    · have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at hmin
      omega

/-- pathwise. With X 0 = 0, every penalized value X x − a|x| is at most the inner oscillation plus
any common bound Z of the annular excesses (osc (n₀ 2^(k+1)) − a n₀ 2^k)₊. -/
lemma penal_le (X : Profile ℝ) (hX0 : X 0 = 0) {n0 : ℕ} (h0 : 0 < n0) {a : ℝ} (ha : 0 < a) (Z : ℝ)
    (hZ : ∀ k : ℕ, max (osc (n0 * 2^(k+1)) X - a * ((n0 * 2^k : ℕ) : ℝ)) 0 ≤ Z)
    (x : ℤ) : X x - a * |(x:ℝ)| ≤ osc n0 X + Z := by
  have hZ0 : 0 ≤ Z := (le_max_right _ _).trans (hZ 0)
  have hax : 0 ≤ a * |(x:ℝ)| := mul_nonneg ha.le (abs_nonneg _)
  have habs : ((x.natAbs : ℕ) : ℝ) = |(x:ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  by_cases hm : x.natAbs ≤ n0
  · have h := le_osc hm X
    rw [hX0, sub_zero] at h
    linarith [le_abs_self (X x)]
  · obtain ⟨k, hk1, hk2⟩ := annulus h0 (lt_of_not_ge hm)
    have h := le_osc hk2 X
    rw [hX0, sub_zero] at h
    have hlt : ((n0 * 2^k : ℕ) : ℝ) ≤ |(x:ℝ)| := by
      rw [← habs]; exact_mod_cast hk1.le
    have hmul : a * ((n0 * 2^k : ℕ) : ℝ) ≤ a * |(x:ℝ)| := mul_le_mul_of_nonneg_left hlt ha.le
    have hk := hZ k
    have hmx := le_max_left (osc (n0 * 2^(k+1)) X - a * ((n0 * 2^k : ℕ) : ℝ)) 0
    linarith [le_abs_self (X x), osc_nonneg n0 X]

/-- The positive excess is below the fourth moment over b³. -/
lemma hinge4 {o b : ℝ} (ho : 0 ≤ o) (hb : 0 < b) : max (o - b) 0 ≤ o^4 / b^3 := by
  have hq : 0 ≤ o^4 / b^3 := by positivity
  rcases le_or_gt o b with h | h
  · rw [max_eq_right (by linarith)]; exact hq
  · rw [max_eq_left (by linarith), le_div_iff₀ (by positivity)]
    have h3 : b^3 ≤ o^3 := pow_le_pow_left₀ hb.le h.le 3
    nlinarith [pow_nonneg ho 3]

/-- One annulus: the fourth moment bound gives the expected excess. -/
lemma excess_lintegral {σ : Measure (Profile ℝ)} [IsProbabilityMeasure σ] {n : ℕ} {b C : ℝ}
    (hb : 0 < b)
    (hmom : Endgame.Moment σ (fun X => osc n X) 4 C (Real.sqrt n)) :
    ∫⁻ X, ENNReal.ofReal (max (osc n X - b) 0) ∂σ ≤ ENNReal.ofReal (C * (n:ℝ)^2 / b^3) := by
  obtain ⟨hme, hint, hle⟩ := hmom
  have e4 : ∀ X : Profile ℝ, |osc n X| ^ (4:ℝ) = osc n X ^ 4 := by
    intro X
    rw [abs_of_nonneg (osc_nonneg n X), show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  have es : Real.sqrt n ^ (4:ℝ) = (n:ℝ)^2 := by
    rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast,
      show Real.sqrt n ^ 4 = (Real.sqrt n ^ 2)^2 by ring, Real.sq_sqrt (Nat.cast_nonneg n)]
  simp only [e4] at hint hle
  rw [es] at hle
  have iq : Integrable (fun X => osc n X ^ 4 / b^3) σ := hint.div_const _
  calc ∫⁻ X, ENNReal.ofReal (max (osc n X - b) 0) ∂σ
      ≤ ∫⁻ X, ENNReal.ofReal (osc n X ^ 4 / b^3) ∂σ :=
        lintegral_mono fun X => ENNReal.ofReal_le_ofReal (hinge4 (osc_nonneg n X) hb)
    _ = ENNReal.ofReal (∫ X, osc n X ^ 4 / b^3 ∂σ) :=
        (ofReal_integral_eq_lintegral_ofReal iq
          (Filter.Eventually.of_forall fun X => by
            have := osc_nonneg n X
            positivity)).symm
    _ ≤ ENNReal.ofReal (C * (n:ℝ)^2 / b^3) := by
        apply ENNReal.ofReal_le_ofReal
        rw [integral_div]
        exact div_le_div_of_nonneg_right hle (by positivity)

/-- Constants before σ, B and ε: Φ_ε is a.s. finite, integrable, and E Φ_ε ≤ C B/ε³. -/
theorem penalized_mean (K : ℕ → ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ (σ : Measure (Profile ℝ)) [IsProbabilityMeasure σ], (∀ᵐ X ∂σ, X 0 = 0) →
      SpatialMoments σ id K → ∀ B ε : ℝ, 1 ≤ B → 0 < ε → ε ≤ 1 →
        (∀ᵐ X ∂σ, BddAbove (range fun x : ℤ => X x - ε * |(x:ℝ)| / (2*B))) ∧
        Integrable (penalized B ε) σ ∧
        ∫ X, penalized B ε X ∂σ ≤ C * B / ε^3 := by
  obtain ⟨C1, hC1, h1⟩ := spatialOscillation.{0}.1 K 1 le_rfl
  obtain ⟨C4, hC4, h4⟩ := spatialOscillation.{0}.1 K 4 (by norm_num)
  refine ⟨2*C1 + 64*C4, by positivity, ?_⟩
  intro σ _ hσ0 hmom B ε hB hε hε1
  have M1 := h1 (Profile ℝ) σ id hmom
  have M4 := h4 (Profile ℝ) σ id hmom
  have hB0 : 0 < B := by linarith
  set a := ε / (2*B) with ha_def
  have ha : 0 < a := by positivity
  set n0 := ⌈B^2⌉₊ with hn0_def
  have hBn : B^2 ≤ (n0:ℝ) := Nat.le_ceil _
  have hn0 : 0 < n0 := Nat.ceil_pos.mpr (by positivity)
  have hn0' : (n0:ℝ) < B^2 + 1 := Nat.ceil_lt_add_one (by positivity)
  -- the annular excesses
  let T : ℕ → Profile ℝ → ℝ≥0∞ := fun k X =>
    ENNReal.ofReal (max (osc (n0 * 2^(k+1)) X - a * ((n0 * 2^k : ℕ) : ℝ)) 0)
  let Z : Profile ℝ → ℝ≥0∞ := fun X => ∑' k, T k X
  have hpos : ∀ k : ℕ, 1 ≤ n0 * 2^(k+1) := fun k =>
    Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hTmeas : ∀ k, Measurable (T k) := fun k =>
    ENNReal.measurable_ofReal.comp
      (((osc_meas _).sub_const _).max measurable_const)
  have hTm : ∀ k, AEMeasurable (T k) σ := fun k => (hTmeas k).aemeasurable
  have hZmeas : Measurable Z := by
    have e : Z = fun X => ⨆ s : Finset ℕ, ∑ k ∈ s, T k X := by
      funext X; exact tsum_eq_iSup_sum
    rw [e]
    exact Measurable.iSup fun s => Finset.measurable_sum s fun k _ => hTmeas k
  have hZm : AEMeasurable Z σ := hZmeas.aemeasurable
  set c := 4 * C4 / (a^3 * n0) with hc_def
  have hc : 0 ≤ c := by positivity
  have hTk : ∀ k : ℕ, ∫⁻ X, T k X ∂σ ≤ ENNReal.ofReal (c * (1/2)^k) := by
    intro k
    have hb : 0 < a * ((n0 * 2^k : ℕ) : ℝ) := by positivity
    refine (excess_lintegral hb (M4 (n0 * 2^(k+1)) (hpos k) 0)).trans
      (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    push_cast
    rw [hc_def, one_div_pow, pow_succ]
    field_simp
    ring
  have hZint : ∫⁻ X, Z X ∂σ ≤ ENNReal.ofReal (c * 2) := by
    calc ∫⁻ X, Z X ∂σ = ∑' k, ∫⁻ X, T k X ∂σ := lintegral_tsum hTm
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (c * (1/2)^k) := tsum_le_tsum hTk
      _ = ENNReal.ofReal (∑' k : ℕ, c * (1/2:ℝ)^k) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
            (summable_geometric_two.mul_left c)).symm
      _ = ENNReal.ofReal (c * 2) := by rw [tsum_mul_left, tsum_geometric_two]
  have hZfin : ∫⁻ X, Z X ∂σ ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hZint
  have hZlt : ∀ᵐ X ∂σ, Z X < ∞ := ae_lt_top' hZm hZfin
  -- pathwise bound on the good set
  have hpen : ∀ X : Profile ℝ, ∀ x : ℤ, X x - ε * |(x:ℝ)| / (2*B) = X x - a * |(x:ℝ)| := by
    intro X x; rw [ha_def]; ring
  have hgood : ∀ᵐ X ∂σ, X 0 = 0 ∧ Z X < ∞ := hσ0.and hZlt
  have hbound : ∀ᵐ X ∂σ, ∀ x : ℤ,
      X x - ε * |(x:ℝ)| / (2*B) ≤ osc n0 X + (Z X).toReal := by
    filter_upwards [hgood] with X hX x
    rw [hpen]
    refine penal_le X hX.1 hn0 ha _ (fun k => ?_) x
    have hle : T k X ≤ Z X := le_tsum (f := fun k => T k X) k
    exact (ENNReal.ofReal_le_iff_le_toReal hX.2.ne).mp hle
  have hbdd : ∀ᵐ X ∂σ, BddAbove (range fun x : ℤ => X x - ε * |(x:ℝ)| / (2*B)) := by
    filter_upwards [hbound] with X hX
    exact ⟨_, by rintro _ ⟨x, rfl⟩; exact hX x⟩
  have hup : ∀ᵐ X ∂σ, penalized B ε X ≤ osc n0 X + (Z X).toReal := by
    filter_upwards [hbound] with X hX
    exact ciSup_le hX
  have hlow : ∀ᵐ X ∂σ, 0 ≤ penalized B ε X := by
    filter_upwards [hbdd, hσ0] with X hX hX0
    have := le_ciSup hX (0:ℤ)
    simp only [hX0, Int.cast_zero, abs_zero, mul_zero, zero_div, sub_zero] at this
    exact this
  -- integrability
  have iO : Integrable (osc n0) σ := by
    have := (M1 n0 hn0 0).2.1
    simpa [Real.rpow_one, abs_of_nonneg (osc_nonneg n0 _)] using this
  have iZ : Integrable (fun X => (Z X).toReal) σ := integrable_toReal_of_lintegral_ne_top hZm hZfin
  have hmeas : Measurable (penalized B ε) :=
    Measurable.iSup fun x => (measurable_pi_apply x).sub measurable_const
  have iP : Integrable (penalized B ε) σ := by
    refine Integrable.mono' (iO.add iZ) hmeas.aestronglyMeasurable ?_
    filter_upwards [hup, hlow] with X hu hl
    rw [Real.norm_eq_abs, abs_of_nonneg hl]
    exact hu
  refine ⟨hbdd, iP, ?_⟩
  -- the mean
  have hI : ∫ X, penalized B ε X ∂σ ≤ ∫ X, (osc n0 X + (Z X).toReal) ∂σ :=
    integral_mono_ae iP (iO.add iZ) hup
  rw [integral_add iO iZ] at hI
  have hO : ∫ X, osc n0 X ∂σ ≤ C1 * Real.sqrt n0 := by
    have := (M1 n0 hn0 0).2.2
    simpa [Real.rpow_one, abs_of_nonneg (osc_nonneg n0 _)] using this
  have hZr : ∫ X, (Z X).toReal ∂σ ≤ c * 2 := by
    rw [integral_toReal hZm hZlt]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hZint
  have hsq : Real.sqrt n0 ≤ 2*B := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hε3 : ε^3 ≤ 1 := pow_le_one₀ hε.le hε1
  have hε3p : 0 < ε^3 := by positivity
  have hfirst : C1 * Real.sqrt n0 ≤ 2*C1*B/ε^3 := by
    rw [le_div_iff₀ hε3p]
    have : C1 * Real.sqrt n0 ≤ 2*C1*B := by nlinarith
    nlinarith [mul_pos hC1 hB0]
  have hsecond : c * 2 ≤ 64*C4*B/ε^3 := by
    rw [hc_def, ha_def]
    have hn0p : (0:ℝ) < n0 := by exact_mod_cast hn0
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hε3p]
    field_simp
    nlinarith [mul_pos hC4 hε3p, pow_pos hB0 3, pow_pos hB0 2]
  have htot : C1 * Real.sqrt n0 + c * 2 ≤ (2*C1 + 64*C4) * B / ε^3 := by
    have : (2*C1 + 64*C4) * B / ε^3 = 2*C1*B/ε^3 + 64*C4*B/ε^3 := by ring
    rw [this]; linarith
  linarith

end TetrominoDeposition.Cell.FixedSecond
