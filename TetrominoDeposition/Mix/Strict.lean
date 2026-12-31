/-
Le Chen. The uniform strict chord, E:power-strict for 0 < α ≤ 1, from the
growth of the variance, the edge estimates and the Lipschitz bound of the speed. Book, Chapter
14. One age serves every fraction, so there is no limit in the fraction.
-/
module

public import TetrominoDeposition.Mix.GrowthTarget
public import TetrominoDeposition.Mix.PowerTarget
public import TetrominoDeposition.Mix.ChordTarget
public import TetrominoDeposition.Mix.ScoreTarget
import TetrominoDeposition.Ages.SpeedInputSpread
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Mix

open Ages

universe v

/-- A bound on a norm of order at least two bounds the second moment. -/
lemma second_le {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    {g : S → ℝ} {p : ENNReal} (hp : 2 ≤ p) (hg : MemLp g p P) {M : ℝ}
    (h : (eLpNorm g p P).toReal ≤ M) : (∫ ω, g ω ^ 2 ∂P) ≤ M ^ 2 := by
  have h2 : MemLp g 2 P := hg.mono_exponent hp
  have hM : 0 ≤ M := ENNReal.toReal_nonneg.trans h
  have e : (eLpNorm g 2 P).toReal ≤ M :=
    (ENNReal.toReal_mono hg.eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le hp)).trans h
  have h0 : 0 ≤ ∫ ω, g ω ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  rw [h2.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofReal (by positivity)] at e
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at e
  rw [show (2:ℝ)⁻¹ = 1/2 by norm_num, ← Real.sqrt_eq_rpow] at e
  calc _ = √(∫ ω, g ω ^ 2 ∂P) ^ 2 := (Real.sq_sqrt h0).symm
    _ ≤ M ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) e 2

/-- Near the edge the flat variance is at most of order r^(1/8). -/
lemma edge_variance {S : Type v} [MeasurableSpace S] (X : Diagram S) {R K : ℝ} (hR : 1 ≤ R)
    (h : EdgeSize X R K) :
    variance (X.score 0 R 0 0) X.law ≤ 4 * K ^ 2 * R ^ (1/8 : ℝ) := by
  obtain ⟨⟨m1, n1⟩, m2, n2⟩ := h.2 R ⟨hR, le_rfl⟩
  have hR0 : 0 < R := by linarith
  have hi : Integrable (X.score 0 R 0 0) X.law := SpeedInputProof.score_int X 0 R 0 0
  have hb : ∀ ω, |X.score 0 R 0 0 ω - R * X.speed 0| ≤ excess X R ω + shortfall X R ω := by
    intro ω
    have hm : (0:ℤ) ∈ Finset.Icc (-⌊R⌋) ⌊R⌋ := by
      have : 0 ≤ ⌊R⌋ := Int.floor_nonneg.2 hR0.le
      rw [Finset.mem_Icc]; omega
    have hx : max (X.score 0 R 0 0 ω - R * X.speed 0) 0 ≤ excess X R ω :=
      le_ciSup (f := fun y : Finset.Icc (-⌊R⌋) ⌊R⌋ =>
        max (X.score 0 R 0 y ω - R * X.speed 0) 0) (Set.finite_range _).bddAbove ⟨0, hm⟩
    have h1 := (le_max_left _ _).trans hx
    have h2 := (le_max_right _ _).trans hx
    have h3 : R * X.speed 0 - X.score 0 R 0 0 ω ≤ shortfall X R ω := le_max_left _ _
    have h4 : 0 ≤ shortfall X R ω := le_max_right _ _
    rw [abs_le]; constructor <;> linarith
  have hs : MemLp (excess X R + shortfall X R) 80 X.law := m1.add m2
  have hn : (eLpNorm (excess X R + shortfall X R) 80 X.law).toReal ≤ 2 * K * R ^ (1/16 : ℝ) := by
    have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨m1.eLpNorm_ne_top, m2.eLpNorm_ne_top⟩)
      (eLpNorm_add_le (by norm_num))
    rw [ENNReal.toReal_add m1.eLpNorm_ne_top m2.eLpNorm_ne_top] at ht
    linarith
  have h80 : (2 : ENNReal) ≤ 80 := by norm_num
  have hq : Integrable (fun ω => (excess X R + shortfall X R) ω ^ 2) X.law :=
    (hs.mono_exponent h80).integrable_sq
  rw [← variance_sub_const hi.aestronglyMeasurable (R * X.speed 0)]
  refine (variance_le_expectation_sq (hi.aestronglyMeasurable.sub
    aestronglyMeasurable_const)).trans ?_
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) hq
    (Eventually.of_forall fun ω => ?_)).trans ((second_le h80 hs hn).trans_eq ?_)
  · obtain ⟨l, u⟩ := abs_le.1 (hb ω)
    exact sq_le_sq' l u
  · have e : (R ^ (1/16 : ℝ)) ^ 2 = R ^ (1/8 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le]; norm_num
    rw [mul_pow, e]; ring

/-- **Unit F4, statement B**, from statement A, `EdgeMoments` of F3 and `UniformScore` of F1. -/
theorem strict_of (hg : UniformGrowth.{v}) (he : EdgeMoments.{v}) (hs : UniformScore.{v}) :
    UniformStrict.{v} := by
  obtain ⟨b, c, s₀, hb, hc, -, hv⟩ := hg
  obtain ⟨K, hK⟩ := he
  obtain ⟨_, _, hL⟩ := hs 0 le_rfl
  have ht := tendsto_rpow_atTop (show 0 < b - 1/8 by linarith)
  obtain ⟨R, hR, hR'⟩ := ((ht.eventually_gt_atTop (4 * K ^ 2 / c)).and
    (eventually_ge_atTop (max 2 s₀))).exists
  have h2 : 2 ≤ R := (le_max_left _ _).trans hR'
  have h0 : 0 < R := by linarith
  have hω : 1 / R ≤ 1 / 2 := one_div_le_one_div_of_le two_pos h2
  refine ⟨1 / R, by positivity, by linarith, fun S _ X => ?_⟩
  by_contra hn
  have hn := not_le.1 hn
  have hl : X.speed 1 - X.speed 0 ≤ 1 := by
    have := (le_abs_self _).trans ((hL S X).2.2.2.1 1 0)
    simpa using this
  have hε : (1 - (X.speed 1 - X.speed 0)) * R ≤ 1 := by
    have : 1 - (X.speed 1 - X.speed 0) ≤ 1 / R := by linarith
    exact (mul_le_mul_of_nonneg_right this h0.le).trans_eq (one_div_mul_cancel h0.ne')
  have hE := hK S X (1 - (X.speed 1 - X.speed 0)) R ⟨by linarith, by linarith⟩ (by linarith) hε
  have hu := edge_variance X (by linarith) hE
  have hw := hv S X R ((le_max_right _ _).trans hR')
  have e : R ^ b = R ^ (b - 1/8) * R ^ (1/8 : ℝ) := by
    rw [← Real.rpow_add h0]; congr 1; ring
  have hp : 0 < R ^ (1/8 : ℝ) := Real.rpow_pos_of_pos h0 _
  rw [e, ← mul_assoc] at hw
  have h5 := le_of_mul_le_mul_right (hw.trans hu) hp
  rw [div_lt_iff₀ hc] at hR
  linarith

/-- **Unit F4, statement C**, from statement B and `UniformChord` of F3. -/
theorem saving_of (hs : UniformStrict.{v}) (hc : UniformChord.{v}) : UniformSaving.{v} := by
  obtain ⟨ω, h0, h1, h⟩ := hs
  obtain ⟨γ, C, g0, g1, hC, k⟩ := hc 1 ω one_pos h0 h1
  exact ⟨ω * 1 / 8, γ, C, by linarith, g0, g1, hC, fun S _ X s hs u hu y =>
    k S X (by simpa using h S X) s hs u hu y⟩

end TetrominoDeposition.Mix
