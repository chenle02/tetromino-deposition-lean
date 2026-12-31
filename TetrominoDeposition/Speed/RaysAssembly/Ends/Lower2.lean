/-
Le Chen. A2 (AffineEnds), part 9: clause 3 of EndEstimate, the uniform lower-tail integral.
Book, Chapter 14.
-/
module

public import TetrominoDeposition.Speed.RaysAssembly.Ends.Lower

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

namespace TetrominoDeposition.Speed

open Graphical Cell Ages

namespace Rays.Ends

universe v

lemma lower_clause (hAT : AffineTails.{v}) {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
    {l r u ν h e : ℝ} (hp : Piece X l r u ν h) (hP : Paths X u ν h) (he : e = l ∨ e = r)
    {μ : Measure (Profile ℝ)} [IsProbabilityMeasure μ] (hI : SlopeInvariant X e μ)
    (hS : SpatialMean μ) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ᶠ T : ℝ in atTop,
      (∫ z, max (-Y X e u ν T z - M) 0 ∂(μ.prod X.law)) ≤ ε := by
  intro ε hε
  obtain ⟨hD1, hDt⟩ := horizon hP
  obtain ⟨K, C, c, hK, hC, hc, htail⟩ := winner_tails hAT X hp hD1
  set K' := K * (1 + |e - u|) with hK'
  have hK'p : 0 < K' := by positivity
  obtain ⟨j₀, hj₀, hjε⟩ := stop_small (K := K') (C := 2 * C) hc (ε := ε / 3) (by positivity)
  set Bt := K * (2 * C) * Real.exp (-(c * ((1 : ℕ) : ℝ))) / (1 - Real.exp (-c)) with hBt
  have hr : Real.exp (-c) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hBt0 : 0 ≤ Bt := div_nonneg (by positivity) (by linarith)
  set δ := ε / 3 / (K + Bt + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδK : δ * (Bt + K) + δ = ε / 3 := by
    rw [hδ]; field_simp; ring
  obtain ⟨B, hB0, hB⟩ := window_linear hS hδ0
  refine ⟨K' * j₀, by positivity, ?_⟩
  filter_upwards [htail, eventually_ge_atTop (X.α : ℝ),
    hDt.eventually (eventually_ge_atTop (3 * B / ε))] with T ht hTα hDB
  have hD := hD1 T hTα
  have hDp : 0 < D X u T := by linarith
  have hT0 : 0 ≤ T := le_trans X.pos.le hTα
  have hBD : B / D X u T ≤ ε / 3 := by
    rw [div_le_iff₀ hDp]
    have := (div_le_iff₀ hε).1 hDB
    linarith
  obtain ⟨hYi, -⟩ := mean_zero hI u ν hT0
  set f : Ω → ℝ := fun ω => |(wstart X u T ω : ℝ) - T * ν| / D X u T with hf
  -- tails of the two ω-functions
  have hG : ∀ z : ℝ, 1 ≤ z →
      X.law.real {ω | K' * z < gpart X e u ν T ω} ≤ 2 * C * Real.exp (-(c * z)) := by
    intro z hz
    refine le_trans (measureReal_mono ?_) (ht z hz)
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rintro ⟨h1, h2⟩
    refine absurd hω (not_lt.2 ?_)
    simp only [gpart]
    rw [div_le_iff₀ hDp]
    have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg (e - u))
    have h4 : K' * z * D X u T = K * z * D X u T + |e - u| * (K * z * D X u T) := by
      rw [hK']; ring
    linarith
  have hF : ∀ z : ℝ, 1 ≤ z → X.law.real {ω | K * z < f ω} ≤ 2 * C * Real.exp (-(c * z)) := by
    intro z hz
    refine le_trans (measureReal_mono ?_) (ht z hz)
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rintro ⟨-, h2⟩
    refine absurd hω (not_lt.2 ?_)
    simp only [hf]
    rw [div_le_iff₀ hDp]
    linarith
  have hSG := stop_loss X.law (gpart X e u ν T) hK'p (by positivity : (0 : ℝ) ≤ 2 * C) hc j₀ hj₀ hG
  have hSF := stop_loss X.law f hK (by positivity : (0 : ℝ) ≤ 2 * C) hc 1 le_rfl hF
  -- the ω-part
  have hA : ∫⁻ z, ENNReal.ofReal (max (gpart X e u ν T z.2 - K' * j₀) 0) ∂(μ.prod X.law) ≤
      ENNReal.ofReal (ε / 3) := by
    refine (lintegral_prod_le _).trans ?_
    simp only [lintegral_const, measure_univ, mul_one]
    exact hSG.trans (ENNReal.ofReal_le_ofReal hjε)
  -- the mean distance of the winner start, on scale D
  have hFm : ∫⁻ ω, ENNReal.ofReal (f ω) ∂X.law ≤ ENNReal.ofReal Bt + ENNReal.ofReal K := by
    calc ∫⁻ ω, ENNReal.ofReal (f ω) ∂X.law
        ≤ ∫⁻ ω, ENNReal.ofReal (max (f ω - K * ((1 : ℕ) : ℝ)) 0) + ENNReal.ofReal K ∂X.law := by
          refine lintegral_mono fun ω => ?_
          rw [← ENNReal.ofReal_add (le_max_right _ _) hK.le]
          apply ENNReal.ofReal_le_ofReal
          have := le_max_left (f ω - K * ((1 : ℕ) : ℝ)) 0
          simp only [Nat.cast_one, mul_one] at this ⊢
          linarith
      _ = ∫⁻ ω, ENNReal.ofReal (max (f ω - K * ((1 : ℕ) : ℝ)) 0) ∂X.law + ENNReal.ofReal K := by
          rw [lintegral_add_right' _ aemeasurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal Bt + ENNReal.ofReal K := by gcongr
  -- the profile part
  have hH : ∫⁻ z, ENNReal.ofReal (hpart X u ν T z) ∂(μ.prod X.law) ≤
      ENNReal.ofReal (δ * (Bt + K)) + ENNReal.ofReal (δ + ε / 3) := by
    rw [lintegral_hpart hI hS hDp.le]
    calc ∫⁻ ω, ENNReal.ofReal ((∫ P, wmax P (gap X u ν T ω) ∂μ) / D X u T) ∂X.law
        ≤ ∫⁻ ω, ENNReal.ofReal δ * ENNReal.ofReal (f ω) + ENNReal.ofReal (δ + ε / 3) ∂X.law := by
          refine lintegral_mono fun ω => ?_
          rw [← ENNReal.ofReal_mul hδ0.le, ← ENNReal.ofReal_add
            (mul_nonneg hδ0.le (div_nonneg (abs_nonneg _) hDp.le)) (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have hg : (gap X u ν T ω : ℝ) ≤ |(wstart X u T ω : ℝ) - T * ν| + 1 := by
            have h1 : (gap X u ν T ω : ℝ) = |(wstart X u T ω : ℝ) - ⌊T * ν⌋| := by
              simp only [gap, Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
            have h2 : |T * ν - ⌊T * ν⌋| ≤ 1 := by
              rw [abs_le]
              constructor <;> linarith [Int.floor_le (T * ν), Int.lt_floor_add_one (T * ν)]
            rw [h1]
            calc |(wstart X u T ω : ℝ) - ⌊T * ν⌋|
                = |((wstart X u T ω : ℝ) - T * ν) + (T * ν - ⌊T * ν⌋)| := by ring_nf
              _ ≤ |(wstart X u T ω : ℝ) - T * ν| + |T * ν - ⌊T * ν⌋| := abs_add_le _ _
              _ ≤ _ := by linarith
          have hw := hB (gap X u ν T ω)
          have hδD : δ / D X u T ≤ δ := div_le_self hδ0.le hD
          calc (∫ P, wmax P (gap X u ν T ω) ∂μ) / D X u T
              ≤ (δ * (|(wstart X u T ω : ℝ) - T * ν| + 1) + B) / D X u T := by
                apply div_le_div_of_nonneg_right _ hDp.le
                nlinarith
            _ = δ * f ω + δ / D X u T + B / D X u T := by
                simp only [hf]; field_simp
            _ ≤ δ * f ω + (δ + ε / 3) := by linarith
      _ = ENNReal.ofReal δ * ∫⁻ ω, ENNReal.ofReal (f ω) ∂X.law + ENNReal.ofReal (δ + ε / 3) := by
          rw [lintegral_add_right' _ aemeasurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal δ * (ENNReal.ofReal Bt + ENNReal.ofReal K) + ENNReal.ofReal (δ + ε / 3) := by
          gcongr
      _ = ENNReal.ofReal (δ * (Bt + K)) + ENNReal.ofReal (δ + ε / 3) := by
          rw [← ENNReal.ofReal_add hBt0 hK.le, ← ENNReal.ofReal_mul hδ0.le]
  -- assemble
  have hmz : Integrable (fun z => max (-Y X e u ν T z - K' * j₀) 0) (μ.prod X.law) :=
    Integrable.pos_part (f := fun z => -Y X e u ν T z - K' * j₀) (hYi.neg.sub (integrable_const _))
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun z => max (-Y X e u ν T z - K' * j₀) 0)
    (Eventually.of_forall fun z => le_max_right _ _) hmz.aestronglyMeasurable]
  apply ENNReal.toReal_le_of_le_ofReal hε.le
  calc ∫⁻ z, ENNReal.ofReal (max (-Y X e u ν T z - K' * j₀) 0) ∂(μ.prod X.law)
      ≤ ∫⁻ z, ENNReal.ofReal (max (gpart X e u ν T z.2 - K' * j₀) 0) +
          ENNReal.ofReal (hpart X u ν T z) ∂(μ.prod X.law) := by
        apply lintegral_mono_ae
        filter_upwards [Measure.quasiMeasurePreserving_snd.ae (clocks_ae X)] with z hz
        have hy := neg_Y_le X hp he hDp hz
        have hh : 0 ≤ hpart X u ν T z := div_nonneg (wmax_nonneg _ _) hDp.le
        rw [← ENNReal.ofReal_add (le_max_right _ _) hh]
        apply ENNReal.ofReal_le_ofReal
        apply max_le
        · linarith [le_max_left (gpart X e u ν T z.2 - K' * j₀) 0]
        · exact add_nonneg (le_max_right _ _) hh
    _ = ∫⁻ z, ENNReal.ofReal (max (gpart X e u ν T z.2 - K' * j₀) 0) ∂(μ.prod X.law) +
          ∫⁻ z, ENNReal.ofReal (hpart X u ν T z) ∂(μ.prod X.law) :=
        lintegral_add_right' _
          (ENNReal.measurable_ofReal.comp (hpart_measurable X u ν T)).aemeasurable
    _ ≤ ENNReal.ofReal (ε / 3) + (ENNReal.ofReal (δ * (Bt + K)) + ENNReal.ofReal (δ + ε / 3)) :=
        add_le_add hA hH
    _ = ENNReal.ofReal (ε / 3 + (δ * (Bt + K) + (δ + ε / 3))) := by
        have h1 : 0 ≤ δ * (Bt + K) := mul_nonneg hδ0.le (add_nonneg hBt0 hK.le)
        have h2 : 0 ≤ δ + ε / 3 := by positivity
        rw [ENNReal.ofReal_add (by positivity) (add_nonneg h1 h2), ENNReal.ofReal_add h1 h2]
    _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (by linarith)

end Rays.Ends

end TetrominoDeposition.Speed
