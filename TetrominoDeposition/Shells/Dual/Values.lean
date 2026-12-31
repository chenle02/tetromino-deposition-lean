/-
Le Chen. The deterministic dual: φ and the comparison E:tt-dual. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Dual.Basic

@[expose] public section
noncomputable section

open Set Filter Topology

namespace TetrominoDeposition.Shells.Dual

open Variables (Scales kappa)

variable {S : Scales} {v : ℝ → ℝ}

/-! ### Elementary facts on the values defining φ -/

lemma value_le_phi {q : ℝ} (hb : BddAbove (values v q)) (p : ℝ) :
    p * q - kappa v p ≤ phi v q :=
  le_csSup hb ⟨p, rfl⟩

lemma phi_le {q M : ℝ} (hM : ∀ p, p * q - kappa v p ≤ M) : phi v q ≤ M :=
  csSup_le (range_nonempty _) (by rintro _ ⟨p, rfl⟩; exact hM p)

lemma bddAbove_values {q M : ℝ} (hM : ∀ p, p * q - kappa v p ≤ M) :
    BddAbove (values v q) :=
  ⟨M, by rintro _ ⟨p, rfl⟩; exact hM p⟩

lemma phi_nonneg {q : ℝ} (hb : BddAbove (values v q)) : 0 ≤ phi v q := by
  have := value_le_phi hb 0
  simpa [kappa_zero] using this

namespace Standing

variable (h : Standing S v)
include h

lemma value_le_abs {p q q' : ℝ} (hq : 0 ≤ q) (hqq : q ≤ q') :
    p * q - kappa v p ≤ |p| * q' - kappa v |p| := by
  rw [h.kappa_abs]
  have : p * q ≤ |p| * q' :=
    (mul_le_mul_of_nonneg_right (le_abs_self p) hq).trans
      (mul_le_mul_of_nonneg_left hqq (abs_nonneg p))
  linarith

/-- φ is monotone where the dual is finite (BddAbove at the larger argument), with
boundedness passed downward. -/
lemma phi_mono {q q' : ℝ} (hq : 0 ≤ q) (hqq : q ≤ q') (hb : BddAbove (values v q')) :
    BddAbove (values v q) ∧ phi v q ≤ phi v q' := by
  have key : ∀ p, p * q - kappa v p ≤ phi v q' := fun p =>
    (h.value_le_abs hq hqq).trans (value_le_phi hb |p|)
  exact ⟨bddAbove_values key, phi_le key⟩

/-! ### The comparison at one scale -/

/-- The scale ratio used for both trial slopes. -/
def m₀ (S : Scales) : ℝ := (2 * S.R ^ 2) ^ (1 - 2 * S.b)⁻¹

/-- The slope constant: maximizers at u_r lie in (0, K/b(r)]. -/
def K (S : Scales) : ℝ := S.R * m₀ S ^ S.b

lemma one_le_m₀ : 1 ≤ m₀ S := by
  have hR := h.physical.R_ge
  have hb := h.b_lt
  apply Real.one_le_rpow
  · nlinarith
  · exact inv_nonneg.mpr (by linarith)

lemma m₀_pos : 0 < m₀ S := lt_of_lt_of_le one_pos h.one_le_m₀

lemma K_pos : 0 < K S := by
  have := h.R_pos; have := h.m₀_pos; unfold K; positivity

lemma two_K_sq : 2 * K S ^ 2 = m₀ S := by
  have hm := h.m₀_pos
  have hb := h.b_lt
  have h1 : m₀ S ^ (1 - 2 * S.b) = 2 * S.R ^ 2 :=
    Real.rpow_inv_rpow (by positivity) (by linarith)
  have h2 : m₀ S = m₀ S ^ (2 * S.b) * m₀ S ^ (1 - 2 * S.b) := by
    rw [← Real.rpow_add hm]; simp
  have h3 : (m₀ S ^ S.b) ^ 2 = m₀ S ^ (2 * S.b) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm.le]; ring_nf
  unfold K
  rw [mul_pow, h3]
  rw [h1] at h2
  linarith

/-- E:tt-dual at one scale r ≥ m₀ t₀, with attainment and slopes. -/
lemma comparison_at {r : ℝ} (hr : S.t₀ * m₀ S ≤ r) :
    BddAbove (values v (S.u r)) ∧
    S.B r / (2 * K S * r) ≤ phi v (S.u r) ∧ phi v (S.u r) ≤ K S * S.B r / r ∧
    (∃ p, p * S.u r - kappa v p = phi v (S.u r)) ∧
    ∀ p, p * S.u r - kappa v p = phi v (S.u r) → 0 < p ∧ p ≤ K S / S.B r := by
  have hm1 := h.one_le_m₀
  have hm := h.m₀_pos
  have hK := h.K_pos
  have hKK := h.two_K_sq
  have ht₀ := h.t₀_pos
  have hrt : S.t₀ ≤ r := le_trans (le_mul_of_one_le_right ht₀.le hm1) hr
  have hr0 : 0 < r := ht₀.trans_le hrt
  have hrm : S.t₀ ≤ r / m₀ S := by rw [le_div_iff₀ hm]; exact hr
  have hB := h.B_pos hr0
  set B := S.B r with hBdef
  set u := S.u r with hudef
  have hu : u = B ^ 2 / r := rfl
  have hu0 : 0 < u := h.u_pos hr0
  set g : ℝ → ℝ := fun p => p * u - kappa v p with hg
  set c := K S / B with hc
  have hc0 : 0 < c := div_pos hK hB
  -- the value at c is negative
  have hlow := h.kappa_lower hrm hm1
  have hKdef : S.R * m₀ S ^ S.b = K S := rfl
  rw [hKdef] at hlow
  have hgc : g c ≤ -(K S * B / r) := by
    have e1 : c * u = K S * B / r := by
      rw [hc, hu]; field_simp
    have e2 : B / K S * m₀ S / r = 2 * K S * B / r := by
      rw [← hKK]; field_simp
    simp only [hg]
    rw [e1]
    rw [e2] at hlow
    have : -(K S * B / r) = K S * B / r - 2 * K S * B / r := by ring
    linarith
  have hneg : 0 < K S * B / r := by positivity
  -- values beyond c are negative
  have hbig : ∀ p, c ≤ p → g p < 0 := by
    intro p hp
    have hp0 : 0 < p := hc0.trans_le hp
    have hs : c / p ≤ 1 := (div_le_one hp0).mpr hp
    have hk := h.kappa_mul_le (div_nonneg hc0.le hp0.le) hs p
    rw [div_mul_cancel₀ _ hp0.ne'] at hk
    -- κ p ≥ (p / c) κ c
    have hk' : p / c * kappa v c ≤ kappa v p := by
      have := mul_le_mul_of_nonneg_left hk (div_nonneg hp0.le hc0.le)
      calc p / c * kappa v c ≤ p / c * (c / p * kappa v p) := this
        _ = kappa v p := by field_simp
    have : g p ≤ p / c * g c := by
      simp only [hg]
      have : p / c * (c * u - kappa v c) = p * u - p / c * kappa v c := by
        field_simp
      linarith
    have hpc : 0 < p / c := div_pos hp0 hc0
    nlinarith
  have hnonpos : ∀ p, p ≤ 0 → g p ≤ 0 := by
    intro p hp
    simp only [hg]
    nlinarith [h.kappa_nonneg p]
  -- attainment on [0, c]
  have hcont : Continuous g := by
    simp only [hg]; exact (continuous_id.mul continuous_const).sub h.kappa_continuous
  obtain ⟨p₀, hp₀, hmax⟩ := (isCompact_Icc (a := 0) (b := c)).exists_isMaxOn
    (nonempty_Icc.mpr hc0.le) hcont.continuousOn
  have hg0 : g 0 = 0 := by simp [hg, kappa_zero]
  have hglob : ∀ p, g p ≤ g p₀ := by
    intro p
    have h0 : g 0 ≤ g p₀ := hmax (mem_Icc.mpr ⟨le_rfl, hc0.le⟩)
    rcases le_or_gt p 0 with hp | hp
    · linarith [hnonpos p hp]
    rcases le_or_gt c p with hpc | hpc
    · linarith [hbig p hpc]
    · exact hmax (mem_Icc.mpr ⟨hp.le, hpc.le⟩)
  have hbdd : BddAbove (values v u) := bddAbove_values hglob
  have hphi : phi v u = g p₀ := le_antisymm (phi_le hglob) (value_le_phi hbdd p₀)
  -- the lower trial slope
  have hup := h.kappa_upper hrt hm1
  rw [hKdef] at hup
  have hlower : B / (2 * K S * r) ≤ phi v u := by
    have hv := value_le_phi hbdd (1 / (K S * B))
    have e1 : 1 / (K S * B) * u = B / (K S * r) := by
      rw [hu]; field_simp
    have e2 : K S * B / (m₀ S * r) = B / (2 * K S * r) := by
      rw [← hKK]; field_simp
    rw [e2] at hup
    have e3 : B / (K S * r) - B / (2 * K S * r) = B / (2 * K S * r) := by
      field_simp; ring
    linarith
  have hupper : phi v u ≤ K S * B / r := by
    rw [hphi]
    simp only [hg]
    have h1 : p₀ * u ≤ c * u := mul_le_mul_of_nonneg_right hp₀.2 hu0.le
    have e1 : c * u = K S * B / r := by rw [hc, hu]; field_simp
    nlinarith [h.kappa_nonneg p₀]
  refine ⟨hbdd, hlower, hupper, ⟨p₀, hphi.symm ▸ rfl⟩, ?_⟩
  intro p hp
  have hpos : 0 < phi v u := lt_of_lt_of_le (by positivity) hlower
  have hgp : g p = phi v u := hp
  constructor
  · by_contra hn
    linarith [hnonpos p (not_lt.mp hn)]
  · by_contra hn
    linarith [hbig p (not_le.mp hn).le]

/-- E:tt-dual: the comparison, as `Comparison`. -/
theorem comparison : Comparison S v := by
  have hK := h.K_pos
  refine ⟨1 / (2 * K S), K S, by positivity, hK, ?_⟩
  filter_upwards [eventually_ge_atTop (S.t₀ * m₀ S)] with r hr
  obtain ⟨hb, hlo, hhi, hatt, hsl⟩ := h.comparison_at hr
  have hrt : S.t₀ ≤ r :=
    le_trans (le_mul_of_one_le_right h.t₀_pos.le h.one_le_m₀) hr
  have hr0 : 0 < r := h.t₀_pos.trans_le hrt
  have hB := h.B_pos hr0
  have hu : S.u r = S.B r ^ 2 / r := rfl
  have hu0 := h.u_pos hr0
  refine ⟨hb, ?_, hhi, ?_, ?_, hatt, hsl⟩
  · calc 1 / (2 * K S) * S.B r / r = S.B r / (2 * K S * r) := by field_simp
      _ ≤ _ := hlo
  · rw [le_div_iff₀ hu0]
    calc 1 / (2 * K S) / S.B r * S.u r = S.B r / (2 * K S * r) := by
          rw [hu]; field_simp
      _ ≤ _ := hlo
  · rw [div_le_iff₀ hu0]
    calc phi v (S.u r) ≤ K S * S.B r / r := hhi
      _ = K S / S.B r * S.u r := by rw [hu]; field_simp

end Standing

end TetrominoDeposition.Shells.Dual
