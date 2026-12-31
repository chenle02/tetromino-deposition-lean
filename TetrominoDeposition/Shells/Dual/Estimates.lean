/-
Le Chen. The deterministic dual: tripling, the dual power and bounded K_r. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Dual.Values

@[expose] public section
noncomputable section

open Set Filter Topology

namespace TetrominoDeposition.Shells.Dual

open Variables (Scales kappa)

variable {S : Scales} {v : ℝ → ℝ}

namespace Standing

variable (h : Standing S v)
include h

/-- The scale factor for tripling: u_{r/A} ≥ 3 u_r. -/
def A (S : Scales) : ℝ := (3 * S.R ^ 2) ^ (1 - 2 * S.b)⁻¹

lemma one_le_A : 1 ≤ A S := by
  have hR := h.physical.R_ge
  have hb := h.b_lt
  apply Real.one_le_rpow
  · nlinarith
  · exact inv_nonneg.mpr (by linarith)

lemma u_triple {r : ℝ} (hr : S.t₀ ≤ r / A S) : 3 * S.u r ≤ S.u (r / A S) := by
  have hA1 := h.one_le_A
  have hA : 0 < A S := by linarith
  have hb := h.b_lt
  have hs0 : 0 < r / A S := h.t₀_pos.trans_le hr
  have hr0 : 0 < r := by
    have := mul_pos hs0 hA; rwa [div_mul_cancel₀ _ hA.ne'] at this
  have hsr : r / A S ≤ r := div_le_self hr0.le hA1
  have hrat := (h.physical.ratios (r / A S) r hr hsr).2.1
  rw [show r / (r / A S) = A S by field_simp] at hrat
  have hBs := h.B_pos hs0
  have hBr := h.B_pos hr0
  have h1 : S.B r ≤ S.R * A S ^ S.b * S.B (r / A S) := by
    rwa [div_le_iff₀ hBs] at hrat
  have hAb : A S ^ (1 - 2 * S.b) = 3 * S.R ^ 2 :=
    Real.rpow_inv_rpow (by have := h.R_pos; positivity) (by linarith)
  have hsq : (A S ^ S.b) ^ 2 = A S ^ (2 * S.b) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA.le]; ring_nf
  have hsplit : A S = A S ^ (2 * S.b) * A S ^ (1 - 2 * S.b) := by
    rw [← Real.rpow_add hA]; simp
  have h2 : S.B r ^ 2 ≤ S.R ^ 2 * A S ^ (2 * S.b) * S.B (r / A S) ^ 2 := by
    have := pow_le_pow_left₀ hBr.le h1 2
    rw [mul_pow, mul_pow, hsq] at this; linarith
  rw [u_eq, u_eq]
  rw [show S.B (r / A S) ^ 2 / (r / A S) = A S * S.B (r / A S) ^ 2 / r by field_simp]
  rw [mul_div_assoc', div_le_div_iff_of_pos_right hr0]
  rw [hAb] at hsplit
  nlinarith

/-- First inequality of E:tt-dual-power, as `Tripling`. -/
theorem tripling : Tripling v := by
  have hK := h.K_pos
  have hA1 := h.one_le_A
  have hA : 0 < A S := by linarith
  have hm1 := h.one_le_m₀
  have ht₀ := h.t₀_pos
  set rs := S.t₀ * m₀ S * A S with hrs
  have hrs_t : S.t₀ ≤ rs := by
    have : S.t₀ ≤ S.t₀ * m₀ S := le_mul_of_one_le_right ht₀.le hm1
    exact this.trans (le_mul_of_one_le_right (by positivity) hA1)
  have hrs0 : 0 < rs := ht₀.trans_le hrs_t
  refine ⟨S.u rs, 2 * K S ^ 2 * A S, h.u_pos hrs0, by positivity, ?_⟩
  intro q hq hq₀
  obtain ⟨r, hr, rfl⟩ := h.exists_u_eq hrs_t hq hq₀
  have hrA : S.t₀ * m₀ S ≤ r / A S := by rw [le_div_iff₀ hA]; exact hr
  have hr' : S.t₀ * m₀ S ≤ r :=
    le_trans (le_mul_of_one_le_right (by positivity) hA1) hr
  have hrA_t : S.t₀ ≤ r / A S := le_trans (le_mul_of_one_le_right ht₀.le hm1) hrA
  obtain ⟨hb, hlo, -, -, -⟩ := h.comparison_at hr'
  obtain ⟨hbA, -, hhiA, -, -⟩ := h.comparison_at hrA
  have hr0 : 0 < r := hrs0.trans_le hr
  have hs0 : 0 < r / A S := ht₀.trans_le hrA_t
  have h3 := h.u_triple hrA_t
  obtain ⟨hb3, hle⟩ := h.phi_mono (by linarith [h.u_pos hr0]) h3 hbA
  refine ⟨hb, hb3, ?_⟩
  have hBmono : S.B (r / A S) ≤ S.B r := h.B_mono hs0 (div_le_self hr0.le hA1)
  have hB := h.B_pos hr0
  calc phi v (3 * S.u r) ≤ phi v (S.u (r / A S)) := hle
    _ ≤ K S * S.B (r / A S) / (r / A S) := hhiA
    _ ≤ K S * S.B r / (r / A S) := by gcongr
    _ = 2 * K S ^ 2 * A S * (S.B r / (2 * K S * r)) := by field_simp
    _ ≤ 2 * K S ^ 2 * A S * phi v (S.u r) := by gcongr

/-- Second inequality of E:tt-dual-power with a = S.a, as `Power`. -/
theorem power : Power S v := by
  have hK := h.K_pos
  have hm1 := h.one_le_m₀
  have ht₀ := h.t₀_pos
  have hR := h.R_pos
  have ha := h.a_pos
  set rs := S.t₀ * m₀ S with hrs
  have hrs_t : S.t₀ ≤ rs := le_mul_of_one_le_right ht₀.le hm1
  have hrs0 : 0 < rs := ht₀.trans_le hrs_t
  refine ⟨S.u rs, 2 * K S ^ 2 * S.R, h.u_pos hrs0, by positivity, ?_⟩
  intro q hq hq₀ l hl hl1
  obtain ⟨r, hr, rfl⟩ := h.exists_u_eq hrs_t hq hq₀
  have hr_t : S.t₀ ≤ r := hrs_t.trans hr
  have hr0 : 0 < r := ht₀.trans_le hr_t
  have hu0 := h.u_pos hr0
  have hlq : 0 < l * S.u r := mul_pos hl hu0
  have hlq' : l * S.u r ≤ S.u r := mul_le_of_le_one_left hu0.le hl1
  obtain ⟨r', hr', hr'eq⟩ := h.exists_u_eq hr_t hlq hlq'
  have hr'0 : 0 < r' := hr0.trans_le hr'
  obtain ⟨hb, hlo, -, -, -⟩ := h.comparison_at hr
  obtain ⟨hb', -, hhi', -, -⟩ := h.comparison_at (hr.trans hr')
  rw [← hr'eq]
  refine ⟨hb, hb', ?_⟩
  set B := S.B r
  set B' := S.B r'
  have hB : 0 < B := h.B_pos hr0
  have hB' : 0 < B' := h.B_pos hr'0
  have hBB : B ≤ B' := h.B_mono hr0 hr'
  -- l = u r' / u r
  have hl_eq : l = (B' ^ 2 / r') / (B ^ 2 / r) := by
    rw [← u_eq, ← u_eq, hr'eq]; field_simp
  -- r / r' ≤ l
  have hrr : r / r' ≤ l := by
    rw [hl_eq]
    have : B ^ 2 ≤ B' ^ 2 := pow_le_pow_left₀ hB.le hBB 2
    calc r / r' = (B ^ 2 / r') / (B ^ 2 / r) := by field_simp
      _ ≤ (B' ^ 2 / r') / (B ^ 2 / r) := by gcongr
  -- B / B' ≤ R l^a
  have hrat := (h.physical.ratios r r' hr_t hr').1
  have hBB' : B / B' ≤ S.R * l ^ S.a := by
    have h1 : (1 / l) ^ S.a ≤ (r' / r) ^ S.a := by
      apply Real.rpow_le_rpow (by positivity)
      · rw [one_div_le hl (by positivity)]
        calc 1 / (r' / r) = r / r' := by field_simp
          _ ≤ l := hrr
      · exact ha.le
    rw [Real.div_rpow zero_le_one hl.le, Real.one_rpow] at h1
    have hla : 0 < l ^ S.a := Real.rpow_pos_of_pos hl _
    rw [div_le_iff₀ hB']
    -- from (r'/r)^a / R ≤ B'/B
    rw [div_le_div_iff₀ hR hB] at hrat
    have h2 : 1 / l ^ S.a * B ≤ S.R * B' := by
      calc 1 / l ^ S.a * B ≤ (r' / r) ^ S.a * B := by gcongr
        _ ≤ S.R * B' := by linarith [hrat]
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hla] at h2
    linarith [h2]
  have hla : l ^ (1 + S.a) = l * l ^ S.a := by
    rw [Real.rpow_add hl, Real.rpow_one]
  calc phi v (S.u r') ≤ K S * B' / r' := hhi'
    _ = K S * l * (B / B') * (B / r) := by
        rw [hl_eq]; field_simp
    _ ≤ K S * l * (S.R * l ^ S.a) * (B / r) := by gcongr
    _ = 2 * K S ^ 2 * S.R * l ^ (1 + S.a) * (B / (2 * K S * r)) := by
        rw [hla]; field_simp
    _ ≤ 2 * K S ^ 2 * S.R * l ^ (1 + S.a) * phi v (S.u r) := by gcongr

/-- E:tt-K, as `BoundedK`. -/
theorem boundedK : BoundedK S v := by
  intro P₀
  have hR := h.R_pos
  have hR1 := h.physical.R_ge
  have ha := h.a_pos
  have ht₀ := h.t₀_pos
  set P := max P₀ 1 with hP
  have hP1 : 1 ≤ P := le_max_right _ _
  set m := (S.R * P) ^ S.a⁻¹ with hm
  have hRP : 1 ≤ S.R * P := one_le_mul_of_one_le_of_one_le hR1 hP1
  have hm1 : 1 ≤ m := Real.one_le_rpow hRP (inv_nonneg.mpr ha.le)
  have hm0 : 0 < m := by linarith
  have hma : m ^ S.a = S.R * P := Real.rpow_inv_rpow (by positivity) ha.ne'
  refine ⟨S.R * m, ?_⟩
  filter_upwards [eventually_ge_atTop (S.t₀ * m)] with r hr p hp
  have hrm : S.t₀ ≤ r / m := by rw [le_div_iff₀ hm0]; exact hr
  have hr0 : 0 < r := by
    have := mul_pos (ht₀.trans_le hrm) hm0; rwa [div_mul_cancel₀ _ hm0.ne'] at this
  have hB := h.B_pos hr0
  have hk := h.kappa_upper_K hrm hm1
  rw [hma, show S.R * P / S.R = P by field_simp] at hk
  have hk2 : kappa v (p / S.B r) ≤ kappa v (P / S.B r) := by
    apply h.kappa_abs_le
    rw [abs_div, abs_of_pos hB, abs_of_pos (div_pos (by linarith) hB)]
    exact div_le_div_of_nonneg_right (hp.trans (le_max_left _ _)) hB.le
  calc r * kappa v (p / S.B r) / S.B r ≤ r * kappa v (P / S.B r) / S.B r := by gcongr
    _ ≤ r * (S.R * S.B r / (S.R * P) * m / r) / S.B r := by gcongr
    _ = m / P := by field_simp
    _ ≤ S.R * m := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [mul_le_mul hR1 hP1 zero_le_one hR.le]

end Standing

/-- The four reusable estimates, as `DualLemmas`. -/
theorem dualLemmas : DualLemmas := fun _ _ h =>
  ⟨h.comparison, h.tripling, h.power, h.boundedK⟩

end TetrominoDeposition.Shells.Dual
