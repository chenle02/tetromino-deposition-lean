/-
Le Chen. T:sh-order. The power saving in the mean. The variance test of P:sh-chord and the
lower bound for every jar give the first display of the proof of P:sh-equilibrium for the
tilted physical columns. The envelope comparison gives the same for the anchors. Book, Chapter
20.
-/
module

public import TetrominoDeposition.Sh.AnchorStrictTarget
public import TetrominoDeposition.Sh.AnchorConcentrated
public import TetrominoDeposition.Sh.Equilibrium.Attained
public import TetrominoDeposition.Sh.ChordTarget
public import TetrominoDeposition.TwoPieces.ShJarProof

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Strict

open Graphical Cell _root_.TetrominoDeposition.Speed Equilibrium

universe u

/-- A bound on a higher norm bounds the first absolute moment. -/
lemma mean_of_norm {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {b : ℝ} (hb : 0 ≤ b) (h : MemLp X 4 P) (hM : eLpNorm X 4 P ≤ ENNReal.ofReal b) :
    Integrable X P ∧ ∫ ω, |X ω| ∂P ≤ b := by
  have h1 : MemLp X 1 P := h.mono_exponent (by norm_num)
  refine ⟨memLp_one_iff_integrable.1 h1, ?_⟩
  have k := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1:ENNReal) ≤ 4)).trans hM)
  rw [ENNReal.toReal_ofReal hb] at k
  refine le_trans (le_of_eq ?_) k
  rw [eLpNorm_one_eq_lintegral_eNorm h1.aestronglyMeasurable,
    ← integral_norm_eq_lintegral_eNorm h1.aestronglyMeasurable]
  rfl

/-- The flat variance of the square is not O(t^(1/8)). -/
lemma square_large (hJ : LineVariance.EveryJarLower.{u}) {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts} (hN : Clocks P N) :
    ChordVarianceLarge P N (fun _ _ => (10, false)) := by
  obtain ⟨c, -, sq, -⟩ := TwoPieces.shJarTarget.{u} hJ
  obtain ⟨flat, all⟩ := sq Ω P N hN
  have k := (all _ flat).2.2.2
  intro M
  have e := (k.comp (NNReal.tendsto_coe_atTop.2 tendsto_id)).eventually_gt_atTop M
  refine Eventually.frequently (e.mono fun t ht => ?_)
  simp only [Function.comp, id, Real.toNNReal_coe] at ht
  exact ht

/-- **The mean of the physical columns**, at every site. -/
theorem column_power (hV : ChordVarianceTest.{u}) (hJ : LineVariance.EveryJarLower.{u}) :
    ∃ γ U C : ℝ, 0 < γ ∧ γ ≤ 1/8 ∧ 0 < U ∧ 0 < C ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → Counts),
        Clocks P N → ∀ t : Time, 1 ≤ t → ∀ x : ℝ, |x| ≤ U → ∀ y : ℤ,
          let X := fun ω => scoreFromZero N (fun _ _ => (10, false)) .output x y t ω
          let v := velocity P N (fun _ _ => (10, false))
          Integrable X P ∧ ∫ ω, |X ω - t * v x| ∂P ≤ C * (t:ℝ)^(1/2 - γ) := by
  obtain ⟨z, w, γ, U, C, hγ, -, hU, hC, k⟩ := hV (Measure.dirac ((10, false) : Mark))
    (by rw [square_clock]; exact one_pos)
  obtain ⟨g, hg⟩ := speed_exists anchorSpeeds.{u}
  refine ⟨min γ (1/8), U, C, lt_min hγ (by norm_num), min_le_right _ _, hU, hC, ?_⟩
  intro Ω _ P _ N hN t ht x hx y X v
  have hs : chordSpeed (Measure.dirac ((10, false) : Mark)) P N (fun _ _ => (10, false)) = v := by
    funext q
    simp only [chordSpeed, square_clock, div_one, v]
  have hv (q : ℝ) : v q = 2 * g (q/2) := by
    rw [← (hg Ω P N hN).1]
    simp only [anchorSpeed, v]
    rw [show 2 * (q/2) = q by ring]
    ring
  obtain ⟨-, -, -, -, even, conv, -, -⟩ := hg Ω P N hN
  have hmin (q : ℝ) : g 0 ≤ g q := by
    have := conv.2 (mem_univ q) (mem_univ (-q)) (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    simp only [smul_eq_mul, even] at this
    rw [show 1/2*q + 1/2*(-q) = 0 by ring] at this
    linarith
  have hp : ∃ p : ℝ, -1 < p ∧ p < 1 ∧
      IsChordSlope (chordSpeed (Measure.dirac ((10, false) : Mark)) P N
        (fun _ _ => (10, false))) p := by
    refine ⟨0, by norm_num, by norm_num, fun q => ?_⟩
    rw [hs, hv, hv, zero_div]
    linarith [hmin (q/2)]
  obtain ⟨-, k4, -⟩ := k Ω P N _ (square_inputs hN) hp (square_large hJ hN)
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have h4 := k4 t ht' x hx y
  simp only [ChordNorm, chordScore, chordTime, square_clock, div_one, Real.toNNReal_coe, hs] at h4
  have b0 : 0 ≤ C * (t:ℝ)^(1/2-γ) := by positivity
  obtain ⟨i1, i2⟩ := mean_of_norm b0 (by exact_mod_cast h4.1) (by exact_mod_cast h4.2)
  refine ⟨?_, i2.trans ?_⟩
  · have := i1.add (integrable_const (t * v x))
    refine this.congr (Eventually.of_forall fun ω => ?_)
    simp [X]
  · refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht' ?_) hC.le
    linarith [min_le_left γ (1/8)]

/-- **The first display of the proof**, for the tilted physical columns. -/
theorem tiltedColumnMean (hV : ChordVarianceTest.{u}) (hJ : LineVariance.EveryJarLower.{u}) :
    TiltedColumnMean.{u} := by
  obtain ⟨γ, U, C, h1, h2, h3, h4, k⟩ := column_power hV hJ
  exact ⟨γ, U, C, h1, by linarith, h3, h4, fun Ω _ P _ N hN t ht x hx => k Ω P N hN t ht x hx 0⟩

/-- **The mean of the anchors**, at every site. -/
theorem anchor_power (hV : ChordVarianceTest.{u}) (hJ : LineVariance.EveryJarLower.{u})
    {g : ℝ → ℝ} (hg : SpeedIs.{u} g) :
    ∃ γ U C : ℝ, 0 < γ ∧ γ ≤ 1/8 ∧ 0 < U ∧ 0 < C ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → Counts),
        Clocks P N → ∀ t : Time, 1 ≤ t → ∀ x : ℝ, |x| ≤ U → ∀ i : ℤ,
          ∫ ω, |anchorScore N t x i ω - t * g x| ∂P ≤ C * (t:ℝ)^(1/2 - γ) := by
  obtain ⟨γ, U, C, hγ, hγ1, hU, hC, k⟩ := column_power hV hJ
  let G := |g 0| + U
  have hG : 0 < G := by positivity
  refine ⟨γ, U/2, 2*C + 2*U + 9*G, hγ, hγ1, by positivity, by positivity, ?_⟩
  intro Ω _ P _ N hN t ht x hx i
  obtain ⟨es, hi, -, -, -, -, lip, low⟩ := hg Ω P N hN
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hx2 : |2*x| ≤ U := by rw [abs_mul, abs_of_pos two_pos]; linarith
  have hgx : 1 ≤ g x := by linarith [low x, abs_nonneg x]
  have hgG : g x ≤ G := by
    have := (abs_le.1 (lip x 0)).2
    rw [sub_zero] at this
    have := le_abs_self (g 0)
    simp only [G]; linarith
  have ev : velocity P N (fun _ _ => (10, false)) (2*x) = 2 * g x := by
    rw [← es]; simp only [anchorSpeed]; ring
  have col (a : Time) (ha : 1 ≤ a) : Integrable (column N a x i) P ∧
      ∫ ω, |column N a x i ω - a * (2 * g x)| ∂P ≤ C * (a:ℝ)^(1/2-γ) := by
    have := k Ω P N hN a ha (2*x) hx2 i
    simp only [ev] at this
    exact this
  set q := (t:ℝ)^(1/2-γ) with hq
  have q1 : 1 ≤ q := Real.one_le_rpow ht' (by linarith)
  have hlog : Real.log (2 + (t:ℝ)) ≤ 8 * q := by
    have a1 := Real.log_le_rpow_div (show 0 ≤ 2 + (t:ℝ) by positivity) (show (0:ℝ) < 3/8 by norm_num)
    have a2 : (2 + (t:ℝ))^(3/8:ℝ) ≤ (3 * t)^(3/8:ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    rw [Real.mul_rpow (by norm_num) (by positivity)] at a2
    have a3 : (3:ℝ)^(3/8:ℝ) ≤ 3 := by
      have := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 3 by norm_num)
        (show (3/8:ℝ) ≤ 1 by norm_num)
      rwa [Real.rpow_one] at this
    have a4 : (t:ℝ)^(3/8:ℝ) ≤ q := Real.rpow_le_rpow_of_exponent_le ht' (by linarith)
    have a5 : (0:ℝ) ≤ (t:ℝ)^(3/8:ℝ) := by positivity
    have a6 : (3:ℝ)^(3/8:ℝ) * (t:ℝ)^(3/8:ℝ) ≤ 3 * q := mul_le_mul a3 a4 a5 (by norm_num)
    rw [le_div_iff₀ (by norm_num)] at a1
    linarith
  have hl0 : 0 ≤ Real.log (2 + (t:ℝ)) := Real.log_nonneg (by linarith)
  let r := (Real.log (2 + (t:ℝ))).toNNReal
  have hr : (r:ℝ) = Real.log (2 + (t:ℝ)) := Real.coe_toNNReal _ hl0
  -- the mean falls short of the speed by at most a power
  have deficit : t * g x - ∫ ω, anchorScore N t x i ω ∂P ≤ (C + 9 * G) * q := by
    have pos : 0 ≤ ∫ ω, anchorScore N t x i ω ∂P := integral_nonneg_of_ae (by
      filter_upwards [search_event hN] with ω h using score_nonneg h.1 h.2 t x i)
    have hrg : r * g x ≤ 8 * q * G := by
      rw [hr]; exact mul_le_mul hlog hgG (by linarith) (by positivity)
    have hGq : G ≤ G * q := le_mul_of_one_le_right hG.le q1
    have hCq : 0 ≤ C * q := by positivity
    rcases lt_or_ge (t:ℝ) (1 + r) with h | h
    · have : t * g x ≤ (1 + r) * g x := mul_le_mul_of_nonneg_right h.le (by linarith)
      linarith
    · have hrt : r ≤ t := by
        have : (r:ℝ) ≤ t := by linarith
        exact_mod_cast this
      have ha : ((t - r : Time) : ℝ) = t - r := NNReal.coe_sub hrt
      have ha1 : 1 ≤ t - r := by
        have : (1:ℝ) ≤ ((t - r : Time) : ℝ) := by rw [ha]; linarith
        exact_mod_cast this
      obtain ⟨c1, c2⟩ := col (t-r) ha1
      have e := envelope_mean anchorLayer hN (tsub_le_self : t - r ≤ t) x i
      rw [ha, sub_sub_cancel, hr, Real.exp_neg, Real.exp_log (by positivity)] at e
      set M := ∫ ω, column N (t-r) x i ω ∂P
      have m1 : |M - ((t - r : Time):ℝ) * (2 * g x)| ≤ C * q := by
        have : M - ((t - r : Time):ℝ) * (2 * g x) =
            ∫ ω, (column N (t-r) x i ω - ((t - r : Time):ℝ) * (2 * g x)) ∂P := by
          rw [integral_sub c1 (integrable_const _)]
          simp [M]
        rw [this]
        refine abs_integral_le_integral_abs.trans (c2.trans ?_)
        refine mul_le_mul_of_nonneg_left ?_ hC.le
        exact Real.rpow_le_rpow (NNReal.coe_nonneg _) (by rw [ha]; linarith [r.coe_nonneg])
          (by linarith)
      have m2 : M ≤ 2 * (((t - r : Time):ℝ) * g x) := by
        have := column_mean_le hN (t-r) x i
        rwa [es] at this
      rw [ha] at m1 m2
      have m3 := (abs_le.1 m1).1
      have loss : (2 + (t:ℝ))⁻¹ * (M / 2) ≤ G := by
        rw [inv_mul_le_iff₀ (by positivity)]
        have u1 : ((t:ℝ) - r) * g x ≤ t * G :=
          mul_le_mul (by linarith [r.coe_nonneg]) hgG (by linarith) (by positivity)
        linarith
      linarith
  -- the positive part is that of the column
  have i0 : Integrable (fun ω => anchorScore N t x i ω - t * g x) P :=
    (hi t x i).sub (integrable_const _)
  obtain ⟨c1, c2⟩ := col t ht
  have i1 : Integrable (fun ω => |column N t x i ω - t * (2 * g x)|) P :=
    (c1.sub (integrable_const _)).abs
  have pt : ∀ᵐ ω ∂P, |anchorScore N t x i ω - t * g x| ≤
      (|column N t x i ω - t * (2 * g x)| + 2 * |x|) - (anchorScore N t x i ω - t * g x) := by
    filter_upwards [search_event hN] with ω h
    have a1 : anchorScore N t x i ω ≤ column N t x i ω / 2 + |x| := score_le_column h.1 t x i
    have a2 := le_abs_self (column N t x i ω - t * (2 * g x))
    have a3 := abs_nonneg (column N t x i ω - t * (2 * g x))
    have a4 := abs_nonneg x
    rcases abs_cases (anchorScore N t x i ω - t * g x) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith
  have i2 : Integrable (fun ω => |column N t x i ω - t * (2 * g x)| + 2 * |x|) P :=
    i1.add (integrable_const _)
  have fin := integral_mono_ae i0.abs (i2.sub i0) pt
  have e1 : ∫ ω, ((|column N t x i ω - t * (2 * g x)| + 2 * |x|) -
      (anchorScore N t x i ω - t * g x)) ∂P =
      (∫ ω, |column N t x i ω - t * (2 * g x)| ∂P + 2 * |x|) -
        (∫ ω, anchorScore N t x i ω ∂P - t * g x) := by
    rw [integral_sub i2 i0, integral_add i1 (integrable_const _),
      integral_sub (hi t x i) (integrable_const _)]
    simp
  have fin' : ∫ ω, |anchorScore N t x i ω - t * g x| ∂P ≤
      (∫ ω, |column N t x i ω - t * (2 * g x)| ∂P + 2 * |x|) -
        (∫ ω, anchorScore N t x i ω ∂P - t * g x) := fin.trans (le_of_eq e1)
  have : U ≤ U * q := le_mul_of_one_le_right hU.le q1
  linarith

end TetrominoDeposition.Sh.Strict
