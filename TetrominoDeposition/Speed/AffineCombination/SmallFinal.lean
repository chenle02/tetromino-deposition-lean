/-
Le Chen. Unit A3 AffineCombination: assembling `Small` from `Translates` and the
endpoint `Law`/`EndEstimate` hypotheses via the proven per-`T` bounds and
scalar endgame.
-/

module

public import TetrominoDeposition.Speed.AffineCombination.SmallAtoms

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
open TetrominoDeposition.Graphical TetrominoDeposition.Cell TetrominoDeposition.Ages

namespace TetrominoDeposition.Speed
namespace Rays
namespace A3

set_option maxHeartbeats 1200000 in
lemma small_of_translates {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}
    {l r u ν h : ℝ} (w : Piece X l r u ν h) (hp : Paths X u ν h)
    {μ₁ μ₂ : Measure (Profile ℝ)}
    (hlaw1 : Law X l μ₁) (hlaw2 : Law X r μ₂)
    (heL : EndEstimate X l u ν μ₁) (heR : EndEstimate X r u ν μ₂)
    (htr : ∀ θ : ℝ, |θ| = h / 4 → Translates X (u + θ) u ν) :
    Small X l r u ν h μ₁ μ₂ := by
  classical
  obtain ⟨hSL1, _, _⟩ := hlaw1
  obtain ⟨hSL2, _, _⟩ := hlaw2
  obtain ⟨hprob1, _⟩ := hSL1
  obtain ⟨hprob2, _⟩ := hSL2
  have : IsProbabilityMeasure μ₁ := hprob1
  have : IsProbabilityMeasure μ₂ := hprob2
  have : IsProbabilityMeasure X.law := X.prob
  obtain ⟨hm, hc, _, ht, _⟩ := hp
  have hD1_ev : ∀ᶠ T : ℝ in atTop, 1 ≤ D X u T := eventually_one_le_D X u hm hc ht
  unfold EndEstimate at heL heR
  dsimp only at heL heR
  obtain ⟨hYl_ev, hRl_all, hUI_l⟩ := heL
  obtain ⟨hYr_ev, hRr_all, hUI_r⟩ := heR
  unfold Small
  dsimp only
  intro θ hθ
  obtain ⟨hrl, _, _, hv, hw_sum, _, _⟩ := piece_speed_lin w hθ
  have hw_l0 : (0 : ℝ) ≤ (r - (u + θ)) / (r - l) := by
    apply div_nonneg _ (by linarith only [hrl])
    linarith only [hv.2]
  have hw_r0 : (0 : ℝ) ≤ ((u + θ) - l) / (r - l) := by
    apply div_nonneg _ (by linarith only [hrl])
    linarith only [hv.1]
  constructor
  · filter_upwards [hYl_ev, hYr_ev] with T hy1 hy2
    have hI1 := mp_integrable (pi_l_mp (X := X) (μ₁ := μ₁) (μ₂ := μ₂)) hy1.1
    have hI2 := mp_integrable (pi_r_mp (X := X) (μ₁ := μ₁) (μ₂ := μ₂)) hy2.1
    have hI1c := hI1.const_mul ((r - (u + θ)) / (r - l))
    have hI2c := hI2.const_mul (((u + θ) - l) / (r - l))
    have hs : Integrable (fun z : (Profile ℝ × Profile ℝ) × Ω =>
        ((r - (u + θ)) / (r - l)) * Y X l u ν T (z.1.1, z.2) +
          (((u + θ) - l) / (r - l)) * Y X r u ν T (z.1.2, z.2)) ((μ₁.prod μ₂).prod X.law) :=
      hI1c.add hI2c
    exact hs
  · apply tendsto_order.2
    refine ⟨?_, ?_⟩
    · intro a' ha'
      exact Filter.Eventually.of_forall (fun T => by
        have h0 : (0 : ℝ) ≤ ∫ z, |mix X l r u ν θ T z| ∂((μ₁.prod μ₂).prod X.law) :=
          integral_nonneg (fun z => abs_nonneg _)
        linarith only [ha', h0])
    · intro η hη
      have hη16 : (0 : ℝ) < η / 16 := by positivity
      obtain ⟨p, R, hp_pos, hR_pos, hT_all⟩ := htr θ hθ (η / 16) hη16
      obtain ⟨M1, hM1_pos, hUI1_ev⟩ := hUI_l (η / 16) hη16
      obtain ⟨M2, hM2_pos, hUI2_ev⟩ := hUI_r (η / 16) hη16
      let M : ℝ := max M1 M2
      have hM_pos : (0 : ℝ) < M := lt_of_lt_of_le hM1_pos (le_max_left M1 M2)
      have hM1_le : M1 ≤ M := le_max_left M1 M2
      have hM2_le : M2 ≤ M := le_max_right M1 M2
      have hMne : M ≠ 0 := ne_of_gt hM_pos
      obtain ⟨A₁, _, hEv₁⟩ := hT_all 1
      obtain ⟨T₁, hT₁all⟩ := eventually_atTop.1 hEv₁
      have h1 := hT₁all T₁ le_rfl
      dsimp only at h1
      obtain ⟨b₁, E₁, _, _, _, hprops₁⟩ := h1
      have hp_le1 : p ≤ 1 := le_trans (hprops₁ (0 : Fin 1)).2.1 measureReal_le_one
      have h1p0 : (0 : ℝ) ≤ 1 - p := by linarith only [hp_le1]
      have h1p1 : (1 : ℝ) - p < 1 := by linarith only [hp_pos]
      have hpow_tend : Tendsto (fun m : ℕ => (1 - p) ^ m) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one h1p0 h1p1
      have hev_pow : ∀ᶠ m : ℕ in atTop, (1 - p) ^ m < η / (16 * M) :=
        Filter.Tendsto.eventually_lt_const (by positivity) hpow_tend
      obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 hev_pow
      have hm_pow : (1 - p) ^ m₀ < η / (16 * M) := hm₀ m₀ le_rfl
      obtain ⟨A, hA_pos, hT_allA⟩ := hT_all m₀
      obtain ⟨Rl, hRl_lim, hRl_ev⟩ := hRl_all A hA_pos
      obtain ⟨Rr, hRr_lim, hRr_ev⟩ := hRr_all A hA_pos
      have hRl_ev_small : ∀ᶠ T : ℝ in atTop, (∫ z, |Rl T z| ∂(μ₁.prod X.law)) < η / 32 :=
        Filter.Tendsto.eventually_lt_const (by positivity) hRl_lim
      have hRr_ev_small : ∀ᶠ T : ℝ in atTop, (∫ z, |Rr T z| ∂(μ₂.prod X.law)) < η / 32 :=
        Filter.Tendsto.eventually_lt_const (by positivity) hRr_lim
      filter_upwards [hD1_ev, hT_allA, hRl_ev, hRr_ev, hYl_ev, hYr_ev, hUI1_ev, hUI2_ev,
        hRl_ev_small, hRr_ev_small, eventually_ge_atTop (1 : ℝ)] with T hD1 hTq hRle hRre hYle hYre
        hUI1 hUI2 hRlS hRrS hT1
      have hT0 : (0 : ℝ) < T := lt_of_lt_of_le zero_lt_one hT1
      dsimp only at hTq
      obtain ⟨b, E, hBbox, _, hindE, hEprops⟩ := hTq
      have hmeas_i : ∀ i : Fin m₀, MeasurableSet (E i) := fun i => (hEprops i).1
      have hp_i : ∀ i : Fin m₀, p ≤ X.law.real (E i) := fun i => (hEprops i).2.1
      let Ptri := (μ₁.prod μ₂).prod X.law
      have : IsProbabilityMeasure Ptri := inferInstance
      let S : Set ((Profile ℝ × Profile ℝ) × Ω) :=
        (fun z : (Profile ℝ × Profile ℝ) × Ω => z.2) ⁻¹' (⋃ i : Fin m₀, E i)
      let Ef : ((Profile ℝ × Profile ℝ) × Ω) → ℝ := fun z =>
        ((r - (u + θ)) / (r - l)) * Rl T (z.1.1, z.2) +
          (((u + θ) - l) / (r - l)) * Rr T (z.1.2, z.2)
      let f : ((Profile ℝ × Profile ℝ) × Ω) → ℝ := mix X l r u ν θ T
      let nU : ((Profile ℝ × Profile ℝ) × Ω) → ℝ := fun z => max (-f z) 0
      let Uex : ((Profile ℝ × Profile ℝ) × Ω) → ℝ := fun z => max (-f z - M) 0
      have hmix_int : Integrable f Ptri := by
        have hI1 := mp_integrable (pi_l_mp (X := X) (μ₁ := μ₁) (μ₂ := μ₂)) hYle.1
        have hI2 := mp_integrable (pi_r_mp (X := X) (μ₁ := μ₁) (μ₂ := μ₂)) hYre.1
        have hI1c := hI1.const_mul ((r - (u + θ)) / (r - l))
        have hI2c := hI2.const_mul (((u + θ) - l) / (r - l))
        exact hI1c.add hI2c
      have hEf_int : Integrable Ef Ptri := by
        have hI1 := mp_integrable (pi_l_mp (X := X) (μ₁ := μ₁) (μ₂ := μ₂)) hRle.1
        have hI2 := mp_integrable (pi_r_mp (X := X) (μ₁ := μ₁) (μ₂ := μ₂)) hRre.1
        have h1 := hI1.const_mul ((r - (u + θ)) / (r - l))
        have h2 := hI2.const_mul (((u + θ) - l) / (r - l))
        exact h1.add h2
      have hall_i : ∀ᵐ z : (Profile ℝ × Profile ℝ) × Ω ∂Ptri, ∀ i : Fin m₀,
          (z.2 ∈ E i → -(η / 16) -
            (((r - (u + θ)) / (r - l)) * Rl T (z.1.1, z.2) +
              (((u + θ) - l) / (r - l)) * Rr T (z.1.2, z.2)) ≤ mix X l r u ν θ T z) := by
        apply ae_all_iff.mpr
        intro i
        exact small_pointwise_lower (X := X) (μ₁ := μ₁) (μ₂ := μ₂) (loss_real := (η / 16) * D X u T)
          (ε₀ := η / 16) w hθ hT0 hD1 (hBbox i) le_rfl (hEprops i).2.2 (Rl T) (Rr T) hRle.2 hRre.2
      have hbound_u : ∀ᵐ z : (Profile ℝ × Profile ℝ) × Ω ∂Ptri,
          z ∈ S → -(η / 16) - Ef z ≤ f z := by
        filter_upwards [hall_i] with z hz hin
        have hin' : z.2 ∈ ⋃ i : Fin m₀, E i := hin
        obtain ⟨i, hzi⟩ := Set.mem_iUnion.mp hin'
        exact hz i hzi
      have hS_meas : MeasurableSet S :=
        MeasurableSet.preimage (MeasurableSet.iUnion hmeas_i) measurable_snd
      have hneg_le : (∫ z, nU z ∂Ptri) ≤
          ((η / 16) + (∫ z, |Ef z| ∂Ptri)) + (M * Ptri.real Sᶜ + ∫ z, Uex z ∂Ptri) :=
        neg_part_int_le (μ := Ptri) (f := f) (Ef := Ef) (S := S) (δ := (η / 16)) (M := M)
          hmix_int hEf_int hS_meas (by positivity) hM_pos.le hbound_u
      have hIE_le : (∫ z, |Ef z| ∂Ptri) ≤
          ((r - (u + θ)) / (r - l)) * (∫ z, |Rl T z| ∂(μ₁.prod X.law)) +
            (((u + θ) - l) / (r - l)) * (∫ z, |Rr T z| ∂(μ₂.prod X.law)) :=
        err_abs_int_le (X := X) (μ₁ := μ₁) (μ₂ := μ₂) hw_l0 hw_r0 (Rl T) (Rr T) hRle.1 hRre.1
      have hIE_lt : (∫ z, |Ef z| ∂Ptri) ≤ η / 32 := by
        have h1 := add_le_add
          (mul_le_mul_of_nonneg_left (le_of_lt hRlS) hw_l0)
          (mul_le_mul_of_nonneg_left (le_of_lt hRrS) hw_r0)
        rw [← add_mul, hw_sum, one_mul] at h1
        exact le_trans hIE_le h1
      have hIU_le : (∫ z, Uex z ∂Ptri) ≤
          ((r - (u + θ)) / (r - l)) * (∫ z, max (-Y X l u ν T z - M1) 0 ∂(μ₁.prod X.law)) +
            (((u + θ) - l) / (r - l)) * (∫ z, max (-Y X r u ν T z - M2) 0 ∂(μ₂.prod X.law)) :=
        u_excess_int_le (X := X) (μ₁ := μ₁) (μ₂ := μ₂) (M := M) hw_l0 hw_r0 hw_sum hM1_le hM2_le
          (Y X l u ν T) (Y X r u ν T) hYle.1 hYre.1
      have hIU_leM : (∫ z, Uex z ∂Ptri) ≤ η / 16 := by
        calc (∫ z, Uex z ∂Ptri) ≤ _ := hIU_le
          _ ≤ ((r - (u + θ)) / (r - l)) * (η / 16) +
              (((u + θ) - l) / (r - l)) * (η / 16) :=
            add_le_add (mul_le_mul_of_nonneg_left hUI1 hw_l0)
              (mul_le_mul_of_nonneg_left hUI2 hw_r0)
          _ = η / 16 := by rw [← add_mul, hw_sum, one_mul]
      have hPS_le : Ptri.real Sᶜ ≤ (1 - p) ^ m₀ :=
        small_S_compl_le (X := X) (μ₁ := μ₁) (μ₂ := μ₂) hindE hmeas_i hp_i
      have hMPS_lt : M * Ptri.real Sᶜ < η / 16 := by
        have h1 := mul_le_mul_of_nonneg_left hPS_le hM_pos.le
        have h2 := mul_lt_mul_of_pos_left hm_pow hM_pos
        have heq16 : M * (η / (16 * M)) = η / 16 := by
          field_simp
        calc M * Ptri.real Sᶜ ≤ M * ((1 - p) ^ m₀) := h1
          _ < M * (η / (16 * M)) := h2
          _ = η / 16 := heq16
      have hzero_f : (∫ z, f z ∂Ptri) = 0 := mix_zero_mean hYle.1 hYre.1 hYle.2 hYre.2
      have hL_eq : (∫ z, |f z| ∂Ptri) = 2 * ∫ z, nU z ∂Ptri :=
        int_abs_eq_two_neg_part hmix_int hzero_f
      exact small_final_scalar hη hL_eq hneg_le hIE_lt hIU_leM hMPS_lt

end A3
end Rays
end TetrominoDeposition.Speed
