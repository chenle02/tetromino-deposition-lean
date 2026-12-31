/-
Le Chen. Proof of L:mix-a31, `UniformStripLoss`: two independent strips below
one flat score, the mean of the strip maximum, and Taylor's inequality at a small exponent.
The width ζ₀ is treated; a narrower strip has a smaller maximum.
-/
module

public import TetrominoDeposition.Mix.StripFlat
public import TetrominoDeposition.Cell.PhysicalExcess.GridSignal
import TetrominoDeposition.Ages.SpeedInputSpread
import TetrominoDeposition.Mix.PathMotionClosure
import TetrominoDeposition.Cell.PhysicalModulusMoment
import TetrominoDeposition.Cell.PhysicalConfinement.Reader
import TetrominoDeposition.Cell.PhysicalConfinement.Copies
import TetrominoDeposition.Cell.PhysicalConfinement.Drift
import TetrominoDeposition.Cell.PhysicalModulusCutLocate
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Mix.StripLoss

open Ages Graphical Cell
open Ages (Diagram)
open Cell.PhysicalConfinement
open PathMotion (physical_mono)

section Osc

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

lemma osc_units (t : ℝ) (n : ℕ) (j : ℤ) (ω : S) :
    Gaussian.oscillation n j (fun i => X.score 0 t 0 i ω) =
      X.d * Gaussian.oscillation n j (PhysicalExcess.gridFlat X.N X.B (X.physical t) ω) := by
  have hd := X.d_pos
  unfold Gaussian.oscillation
  rw [Finset.mul₀_sup' hd.le]
  refine Finset.sup'_congr _ rfl fun i _ => ?_
  change |X.score 0 t 0 (j+i) ω - X.score 0 t 0 j ω| = _
  rw [SpeedInputProof.score_eq, SpeedInputProof.score_eq, zero_div, ← abs_of_pos hd, ← abs_mul,
    abs_of_pos hd]
  unfold PhysicalExcess.gridFlat
  congr 1
  ring

lemma osc_nonneg (n : ℕ) (j : ℤ) (f : Profile ℝ) : 0 ≤ Gaussian.oscillation n j f := by
  unfold Gaussian.oscillation
  exact (abs_nonneg _).trans (Finset.le_sup' (fun i => |f (j+i) - f j|)
    (Finset.mem_Icc.2 ⟨by omega, by omega⟩ : (0:ℤ) ∈ Gaussian.radius n))

/-- Two independent strips below one flat score: the mean of the strip maximum is negative. -/
theorem strip_mean {e t A ζ M z c L O : ℝ} (ht : 0 < t) (hA : 0 < A) (hM : 0 < M)
    (hζ : 0 < ζ) (hw : 1 < ζ * A ^ 2) (hc : 0 < c) (hO : 0 < O)
    (hsmall : O * Real.sqrt (16*ζ) + L / M ≤ c/4)
    (hstat : FlatStats X.law (flatOrigin X.N X.B (X.physical t) (still X) (A / X.d)) c L)
    (hosc : ∀ (n : ℕ) (j : ℤ), 1 ≤ n →
      Integrable (fun ω => Gaussian.oscillation n j (fun i => X.score 0 t 0 i ω) ^ 1) X.law ∧
        ∫ ω, Gaussian.oscillation n j (fun i => X.score 0 t 0 i ω) ^ 1 ∂X.law ≤ O * Real.sqrt n) :
    ∃ Y : S → ℝ, Measurable Y ∧
      (∀ᵐ ω ∂X.law, IsGreatest (physicalStripValues (X.N ω) (marks (X.B ω)) (X.physical e)
        (X.physical t) z (still X) A ζ (M / X.d)) (Y ω)) ∧
      Integrable (fun ω => X.d * Y ω) X.law ∧ ∫ ω, X.d * Y ω ∂X.law ≤ -(c/4) := by
  have := X.prob
  have hd := X.d_pos
  have hT : 0 < (X.physical t : ℝ) := by
    unfold Diagram.physical
    rw [Real.coe_toNNReal _ (div_nonneg ht.le X.pos.le)]
    exact div_pos ht X.pos
  have hK : 0 < M / X.d := div_pos hM hd
  obtain ⟨Y, hY⟩ := stripCopies stripReader X.α S X.law X.N X.B X.clocks (X.physical e)
    (X.physical t) (still X) A ζ (M / X.d) hT hA hζ hw
  obtain ⟨hy, hg, hi, he⟩ := hY z
  have hg' := (hY (z + (⌈9 * ζ * A ^ 2⌉ : ℤ))).2.1
  refine ⟨Y z, hy, hg, ?_⟩
  -- the oscillation on the shifted interval
  have hO' : 0 < O / X.d := div_pos hO hd
  obtain ⟨hsp, hsp'⟩ := spread_bound (w := X.physical e) (z := z) (b := A) (C := O / X.d)
    X.clocks hA hO' hw (fun n hn j => by
      obtain ⟨h₁, h₂⟩ := hosc n j hn
      simp only [osc_units, pow_one, integral_const_mul] at h₁ h₂
      have h₃ : Integrable (fun ω => Gaussian.oscillation n j
          (PhysicalExcess.gridFlat X.N X.B (X.physical t) ω)) X.law := by
        have h := h₁.const_mul X.d⁻¹
        simpa only [inv_mul_cancel_left₀ hd.ne'] using h
      have h₄ : ∫ ω, Gaussian.oscillation n j
          (PhysicalExcess.gridFlat X.N X.B (X.physical t) ω) ∂X.law ≤ O / X.d * Real.sqrt n := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hd]
        rwa [mul_comm]
      refine ⟨h₃.aestronglyMeasurable.aemeasurable, ?_, ?_⟩
      · simpa only [Real.rpow_one, abs_of_nonneg (osc_nonneg _ _ _)] using h₃
      · simpa only [Real.rpow_one, abs_of_nonneg (osc_nonneg _ _ _)] using h₄)
  have hs := slab_stats (w := X.physical e) (j := ⌊z⌋) X.clocks hstat
  -- the comparison, in sticky units
  let Z := slabZ X.N X.B (X.physical e) (X.physical t) (still X) (A / X.d) ⌊z⌋
  let D := fun ω => X.d * spread X.N X.B (X.physical e) (X.physical t) z A ζ ω + Z ω ^ 2 / M
  have hZ (ω : S) : Z ω = X.d * slabZ X.N X.B (X.physical e) (X.physical t) (still X) A ⌊z⌋ ω := by
    simp only [Z, slabZ]
    field_simp
  have hcomp : ∀ {z' : ℝ} {ω : S} {u : ℝ}, good (X.N ω) →
      (z' = z ∨ z' = z + (⌈9 * ζ * A ^ 2⌉ : ℤ)) →
      IsGreatest (physicalStripValues (X.N ω) (marks (X.B ω)) (X.physical e) (X.physical t) z'
        (still X) A ζ (M / X.d)) u → -M ≤ X.d * u ∧ X.d * u ≤ Z ω + D ω := by
    intro z' ω u hgood hz hu
    obtain ⟨h₁, h₂⟩ := strip_comparison hgood hA hK hw hz hu
    have h₃ := mul_le_mul_of_nonneg_left h₁ hd.le
    have h₄ := mul_le_mul_of_nonneg_left h₂ hd.le
    rw [mul_neg, mul_div_cancel₀ _ hd.ne'] at h₃
    refine ⟨h₃, h₄.trans_eq ?_⟩
    simp only [D, hZ]
    field_simp
  have hD : Integrable D X.law := (hsp.const_mul _).add (hs.2.2.2.1.div_const _)
  refine copy_gain (Y' := fun ω => X.d * Y (z + (⌈9 * ζ * A ^ 2⌉ : ℤ)) ω) (Z := Z) (D := D)
    (L := L) hc hM.le (hy.const_mul _) ?_ ?_ hs hD ?_ ?_
  · exact hi.comp (measurable_const_mul X.d) (measurable_const_mul X.d)
  · exact he.comp (measurable_const_mul X.d)
  · simp only [D]
    rw [integral_add (hsp.const_mul _) (hs.2.2.2.1.div_const _), integral_const_mul, integral_div]
    have h₁ := mul_le_mul_of_nonneg_left hsp' hd.le
    rw [← mul_assoc, mul_div_cancel₀ _ hd.ne'] at h₁
    have h₂ := div_le_div_of_nonneg_right hs.2.2.2.2 hM.le
    linarith
  · filter_upwards [hg, hg', search_event X.clocks.1] with ω h₁ h₂ hgood
    have h₃ := hcomp hgood.1 (.inl rfl) h₁
    have h₄ := hcomp hgood.1 (.inr rfl) h₂
    refine ⟨?_, h₃.1, h₃.2, h₄.2⟩
    have : 0 ≤ spread X.N X.B (X.physical e) (X.physical t) z A ζ ω := by
      unfold PhysicalConfinement.spread
      positivity
    positivity

/-- The strip maximum is a measurable function of the record of the interval. -/
theorem strip_reader {e t A ζ M z : ℝ} (he : 0 ≤ e) (ht : 0 < t) (hA : 0 < A) (hζ : 0 < ζ) :
    ∃ G : Counts × Marks → ℝ, Measurable G ∧ ∀ᵐ ω ∂X.law,
      IsGreatest (stripValues X e t A ζ M z ω) (G (slabRecord X e t ω)) := by
  have hT : 0 < (X.physical t : ℝ) := by
    unfold Diagram.physical
    rw [Real.coe_toNNReal _ (div_nonneg ht.le X.pos.le)]
    exact div_pos ht X.pos
  obtain ⟨F, hF, hmax, -⟩ := stripReader (X.physical t) hT z (still X) A ζ (M / X.d) hA hζ
  refine ⟨fun r => X.d * F (r.1, unmark r.2), (hF.comp (measurable_fst.prodMk
    (unmark_meas.comp measurable_snd))).const_mul _, ?_⟩
  filter_upwards [search_event X.clocks.1] with ω hω
  refine greatest_units X he ht ?_
  unfold slabRecord
  rw [X.physical_add he ht.le]
  have h := hmax ((modSlab (X.N ω) (marks (X.B ω)) (X.physical e)
    (X.physical e + X.physical t)).1, unmark (modSlab (X.N ω) (marks (X.B ω)) (X.physical e)
    (X.physical e + X.physical t)).2) (PhysicalModulus.good_modSlab hω.1 _ _ _)
  simp only [record_marks] at h
  rwa [record_values hω.1] at h

/-- A wider strip has more paths. -/
lemma strip_mono {e t A ζ ζ' M z : ℝ} (h : ζ ≤ ζ') (ω : S) :
    stripValues X e t A ζ M z ω ⊆ stripValues X e t A ζ' M z ω := by
  refine insert_subset_insert ?_
  rintro u ⟨x, y, q, cs, h₁, h₂, h₃⟩
  refine ⟨x, y, q, cs, h₁, fun l hl b p hp => (h₂ l hl b p hp).trans ?_, h₃⟩
  gcongr

/-- A path in a strip of half width at most A² starts within A² of the centre. -/
lemma strip_le {e t A ζ M z H : ℝ} (hζ : ζ ≤ 1/16) (ht : 0 < t) {ω : S} {u : ℝ}
    (hu : u ∈ stripValues X e t A ζ M z ω)
    (hH : ∀ (cs : List ℤ) (x y q : ℤ), pathOn X e t ω cs x y q → |(y:ℝ) - z| ≤ A ^ 2 →
      pathValue X t A q ≤ H) : u ≤ max (-M) H := by
  rcases hu with rfl | ⟨x, y, q, cs, h₁, h₂, rfl⟩
  · exact le_max_left _ _
  · refine le_max_of_le_right (hH cs x y q h₁ ?_)
    have h := h₂ 0 ⟨le_rfl, ht.le⟩ false y (start_site X ht.le h₁)
    rw [zero_mul, zero_div, sub_zero] at h
    refine h.trans ?_
    nlinarith [sq_nonneg A]

lemma record_meas (e t : ℝ) : Measurable (slabRecord X e t) :=
  (PhysicalModulus.measurable_modSlab_pair _ _).comp
    (X.clocks.1.1.prodMk (marks_meas.comp X.clocks.2.1))

end Osc

/-- From the integral in [0, ∞] to the real integral. -/
lemma exp_real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ} {θ B : ℝ}
    (hm : Measurable Y) (hB : 0 ≤ B)
    (h : ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * Y ω)) ∂P ≤ ENNReal.ofReal B) :
    Integrable (fun ω => Real.exp (θ * Y ω)) P ∧ ∫ ω, Real.exp (θ * Y ω) ∂P ≤ B := by
  have hs : AEStronglyMeasurable (fun ω => Real.exp (θ * Y ω)) P :=
    (Real.measurable_exp.comp (hm.const_mul θ)).aestronglyMeasurable
  have hp : 0 ≤ᵐ[P] fun ω => Real.exp (θ * Y ω) :=
    Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hs hp).1
    (h.trans_lt ENNReal.ofReal_lt_top).ne, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hp hs]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hB)

/-- **L:mix-a31.** -/
theorem uniform_strip.{v} (hS : UniformScale.{v}) (hO : UniformFlatOscillation.{v})
    (hD : UniformDisplacement.{v}) (hV : UniformDeviation.{v}) (hM : UniformMotion.{v}) :
    UniformStripLoss.{v} := by
  obtain ⟨c₀, q₀, s₀, hc₀, hq₀, hs₀, hS⟩ := hS
  obtain ⟨O, hO⟩ := hO
  obtain ⟨D, c₁, C₁, hDp, -, -, hD⟩ := hD
  obtain ⟨cv, Dv, s₁, hcv, -, hs₁, hV⟩ := hV
  obtain ⟨a, c₂, F, σ, t₀, -, -, hc₂, hF, hσ, ht₀, hM⟩ := hM
  -- the constants
  let c := cv / 2
  have hc : 0 < c := by positivity
  let O₁ := max (O 1) 1
  have hO₁ : 0 < O₁ := one_pos.trans_le (le_max_right _ _)
  let ζ₀ := min (1/16) ((c / (8 * O₁)) ^ 2 / 16)
  have hζ₀ : 0 < ζ₀ := lt_min (by norm_num) (by positivity)
  have hζ₁ : ζ₀ ≤ 1/16 := min_le_left _ _
  have hroot : O₁ * Real.sqrt (16 * ζ₀) ≤ c / 8 := by
    have h : Real.sqrt (16 * ζ₀) ≤ c / (8 * O₁) := by
      rw [Real.sqrt_le_left (by positivity)]
      have : ζ₀ ≤ (c / (8 * O₁)) ^ 2 / 16 := min_le_right _ _
      linarith
    refine (mul_le_mul_of_nonneg_left h hO₁.le).trans_eq ?_
    field_simp
  let C := max (PhysicalModulus.expMomentBound F σ (σ/2)) 1
  have hC : 0 < C := one_pos.trans_le (le_max_right _ _)
  obtain ⟨T, hT⟩ := wide_strip (B := fun s => c₀ * s ^ q₀)
    ((tendsto_rpow_atTop hq₀).const_mul_atTop hc₀) hζ₀
  let M₀ := max 1 (8 * D ^ 2 / c)
  refine ⟨M₀, ζ₀, 1 + C, max (max s₀ s₁) (max t₀ T), le_max_left _ _, hζ₀, hζ₁, by positivity,
    (hs₀.trans (le_max_left _ _)).trans (le_max_left _ _), fun M hMM => ?_⟩
  have hM0 : 0 < M := one_pos.trans_le ((le_max_left _ _).trans hMM)
  have hML : D ^ 2 / M ≤ c / 8 := by
    have h := (le_max_right _ _).trans hMM
    rw [div_le_iff₀ hc] at h
    rw [div_le_iff₀ hM0]
    linarith
  let K := max 1 (σ/4 * M)
  obtain ⟨θ, hθ, hθ₁, hθK, hθr, hθδ⟩ := strip_theta (c := σ/4 * c) (C := C) (K := K)
    (by positivity) hC (le_max_left _ _)
  have hK : 0 < K := one_pos.trans_le (le_max_left _ _)
  refine ⟨θ * (σ/4), θ * (σ/4 * c) / 8, by positivity, by positivity, hθδ, ?_⟩
  intro ζ hζ hζζ S _ X t A ht hA e z he
  have := X.prob
  have h₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans ht
  have h₁ := ((le_max_right _ _).trans (le_max_left _ _)).trans ht
  have h₂ := ((le_max_left _ _).trans (le_max_right _ _)).trans ht
  have h₃ := ((le_max_right _ _).trans (le_max_right _ _)).trans ht
  have ht1 : 1 ≤ t := ht₀.trans h₂
  have ht0 : 0 < t := by linarith
  have hA0 : 0 < A := one_pos.trans_le hA.1
  have hwide : 1 < ζ₀ * A ^ 2 := by
    refine (hT t h₃).trans_le ?_
    have := ((hS S X t h₀).2 A hA).1
    gcongr
  -- the free maximum
  obtain ⟨GH, hGH, hH0, hHt, hHp⟩ := hM S X t A h₂ hA e z he
  have hmH : Measurable fun ω => GH (slabRecord X e t ω) := hGH.comp (record_meas X e t)
  have hfree : ∀ᵐ ω ∂X.law, ∀ (cs : List ℤ) (x y q : ℤ), pathOn X e t ω cs x y q →
      |(y:ℝ) - z| ≤ A ^ 2 → pathValue X t A q ≤ GH (slabRecord X e t ω) := by
    filter_upwards [hHp] with ω hω cs x y q hp hy
    have h := (hω cs x y q hp hy).1 0 ⟨le_rfl, ht0.le⟩ false y (start_site X ht0.le hp)
    simpa using h
  have hmom : ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * (σ/4 * GH (slabRecord X e t ω)))) ∂X.law ≤
      ENNReal.ofReal C := by
    refine le_trans (le_of_eq ?_) ((PhysicalModulus.tail_exp_moment hmH hF hσ (half_pos hσ)
      (half_lt_self hσ) fun h hh => hHt h (zero_le_one.trans hh)).trans
        (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    refine lintegral_congr fun ω => ?_
    congr 2
    ring
  -- the strip of the width ζ₀
  have hstat := origin_flat X (D := D) ht0.le hA0 (hV S X t A h₁ hA).2.1
    ((hD S X t A ht1 hA).2 t ht0.le le_rfl).2.1 ((hD S X t A ht1 hA).2 t ht0.le le_rfl).2.2
  obtain ⟨Y, hY, hYg, hYi, hYm⟩ := strip_mean X (e := e) (z := z) (ζ := ζ₀) (M := M) ht0 hA0 hM0
    hζ₀ hwide hc hO₁ (by linarith : O₁ * Real.sqrt (16 * ζ₀) + D ^ 2 / M ≤ c / 4) hstat
    (fun n j hn => by
      obtain ⟨hi, hb⟩ := hO S X t ht0.le 1 n j le_rfl hn
      refine ⟨hi, hb.trans ?_⟩
      rw [Real.sqrt_eq_rpow, Nat.cast_one]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hYg' : ∀ᵐ ω ∂X.law, IsGreatest (stripValues X e t A ζ₀ M z ω) (X.d * Y ω) :=
    hYg.mono fun ω h => greatest_units X he ht0 h
  have hpair := strip_exp_pair (P := X.law) (Y := fun ω => σ/4 * (X.d * Y ω))
    (H := fun ω => σ/4 * GH (slabRecord X e t ω)) (c := σ/4 * c) hθ hθ₁ hθK hK hC hθr
    ((hY.const_mul _).const_mul _) (hYi.const_mul _)
    (by
      rw [integral_const_mul]
      have := mul_le_mul_of_nonneg_left hYm (show 0 ≤ σ/4 by positivity)
      linarith)
    (hmH.const_mul _) (by
      filter_upwards [hYg', hfree] with ω h₁ h₂
      have h₃ := mul_le_mul_of_nonneg_left (h₁.2 (mem_insert _ _)) (show 0 ≤ σ/4 by positivity)
      have h₄ : X.d * Y ω ≤ GH (slabRecord X e t ω) :=
        (strip_le X hζ₁ ht0 h₁.1 h₂).trans (max_le ((neg_nonpos.2 hM0.le).trans (hH0 ω)) le_rfl)
      refine ⟨?_, le_max_of_le_right (mul_le_mul_of_nonneg_left h₄ (by positivity))⟩
      have h₅ : σ/4 * M ≤ K := le_max_right _ _
      linarith) hmom
  constructor
  · -- a narrower strip has a smaller maximum
    obtain ⟨G, hG, hGg⟩ := strip_reader X (M := M) (z := z) he ht0 hA0 hζ
    refine ⟨G, hG, hGg, exp_real (hG.comp (record_meas X e t)) (by linarith) ?_⟩
    refine (lintegral_mono_ae ?_).trans hpair.1
    filter_upwards [hGg, hYg'] with ω h₁ h₂
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    rw [mul_assoc]
    gcongr
    exact h₂.2 (strip_mono X hζζ ω h₁.1)
  · refine ⟨GH, hGH, hfree, exp_real hmH (by positivity) ?_⟩
    simpa only [mul_assoc] using hpair.2

end TetrominoDeposition.Mix.StripLoss
